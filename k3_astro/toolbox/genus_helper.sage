# genus_helper.sage -- toolbox helper (DESIGN.md section 0 and section 4): a small JSON-in / JSON-out wrapper around
# Sage's Genus() for integral, non-degenerate, symmetric Gram matrices. lattice.py calls it as a subprocess.
#
# This file is written as plain Python against the Sage library (explicit imports, no preparser syntax), so both
#     sage -python genus_helper.sage ...      (preferred: no preparse artifact)
#     sage genus_helper.sage ...              (works too, but Sage then writes genus_helper.sage.py next to this file)
# behave identically.
#
# Protocol: one JSON object on stdin (or --in FILE), one JSON object on stdout.
#   {"op": "genus_of",     "gram": [[...]]}
#   {"op": "same_genus",   "gram1": [[...]], "gram2": [[...]]}
#   {"op": "local_symbol", "gram": [[...]], "p": 2}
#   {"op": "batch",        "requests": [ {...}, ... ]}        -> {"ok": true, "results": [...]}
# Every answer carries "ok". On a bad request: {"ok": false, "error": "..."} and exit code 2 (for a batch, the failing
# entries carry ok=false, the batch itself exits 2 if any entry failed). Entries are plain ints / strings / lists.
#
# Scope: genus symbols are exact invariants computed by Sage (Conway-Sloane symbols). Equal genus is NOT an isometry;
# different genus IS a proof of non-isometry. Nothing here says anything about physics.
#
# Self-test: sage -python genus_helper.sage --self-test
#   positive: the cosmo-box orbit-lattice Gram (certificates/K3_ASTRO_COSMO_BOX.json, orbit_lattice_primitive_gram) has
#             the genus of U + <4> + <4> + <-8>;
#   negative control (must fail as designed): it does NOT have the genus of U + U(4) + <8> (same det, signature, Smith).
import json
import os
import sys

from sage.all import ZZ, matrix, block_diagonal_matrix, prime_divisors
from sage.quadratic_forms.genera.genus import Genus


class RequestError(Exception):
    pass


def _gram(obj, key):
    if key not in obj:
        raise RequestError(f"missing key {key!r}")
    rows = obj[key]
    if not isinstance(rows, list) or not rows or not all(isinstance(r, list) for r in rows):
        raise RequestError(f"{key}: expected a non-empty list of rows")
    n = len(rows)
    if any(len(r) != n for r in rows):
        raise RequestError(f"{key}: not square")
    for r in rows:
        for x in r:
            # integers only (bool excluded); integer-valued strings accepted ("12", "-3") so rationals never slip in
            if isinstance(x, bool):
                raise RequestError(f"{key}: boolean entry")
            if isinstance(x, int):
                continue
            if isinstance(x, str) and x.strip().lstrip("+-").isdigit():
                continue
            raise RequestError(f"{key}: non-integer entry {x!r}")
    G = matrix(ZZ, [[int(x) for x in r] for r in rows])
    if G != G.transpose():
        raise RequestError(f"{key}: not symmetric")
    if G.det() == 0:
        raise RequestError(f"{key}: degenerate (det 0)")
    return G


def _strip(s):
    s = str(s)
    pre = "Genus symbol at "
    if s.startswith(pre):
        s = s.split(":", 1)[1].strip()
    return s


def _local(Gen, p):
    s = Gen.local_symbol(ZZ(p))
    return {"p": int(p), "symbol": _strip(s),
            "canonical_symbol": [[int(x) for x in t] for t in s.canonical_symbol()]}


def _primes(G):
    return sorted(set([2] + [int(q) for q in prime_divisors(abs(G.det()))]))


def genus_of(G):
    Gen = Genus(G)
    sp = Gen.signature_pair()
    return {"rank": int(G.nrows()), "det": int(G.det()), "signature": [int(sp[0]), int(sp[1])],
            "even": all(G[i, i] % 2 == 0 for i in range(G.nrows())),
            "smith": [int(abs(c)) for c in G.smith_form()[0].diagonal()],
            "local_symbols": [_local(Gen, p) for p in _primes(G)],
            "two_adic": _local(Gen, 2)["symbol"]}


def same_genus(G1, G2):
    g1, g2 = Genus(G1), Genus(G2)
    eq = bool(g1 == g2)
    out = {"same_genus": eq, "genus1": genus_of(G1), "genus2": genus_of(G2)}
    if not eq:
        r = []
        if G1.nrows() != G2.nrows():
            r.append("rank")
        if G1.det() != G2.det():
            r.append("det")
        if g1.signature_pair() != g2.signature_pair():
            r.append("signature")
        for p in sorted(set(_primes(G1)) | set(_primes(G2))):
            if g1.local_symbol(ZZ(p)) != g2.local_symbol(ZZ(p)):
                r.append(f"local_symbol_{p}")
        out["differs_at"] = r
    return out


def local_symbol(G, p):
    p = int(p)
    if p < 2 or not ZZ(p).is_prime():
        raise RequestError(f"p = {p} is not a prime")
    return _local(Genus(G), p)


def handle(req):
    if not isinstance(req, dict) or "op" not in req:
        raise RequestError("request must be an object with an 'op'")
    op = req["op"]
    if op == "genus_of":
        return {"ok": True, "op": op, **genus_of(_gram(req, "gram"))}
    if op == "same_genus":
        return {"ok": True, "op": op, **same_genus(_gram(req, "gram1"), _gram(req, "gram2"))}
    if op == "local_symbol":
        p = req.get("p", 2)
        if isinstance(p, bool) or not isinstance(p, int):
            raise RequestError("p must be an integer")
        return {"ok": True, "op": op, **local_symbol(_gram(req, "gram"), p)}
    raise RequestError(f"unknown op {op!r}")


def answer(req):
    """Never raises; returns (answer, all_ok)."""
    if isinstance(req, dict) and req.get("op") == "batch":
        reqs = req.get("requests")
        if not isinstance(reqs, list):
            return {"ok": False, "error": "batch: 'requests' must be a list"}, False
        res = [answer(r)[0] for r in reqs]
        ok = all(r["ok"] for r in res)
        return {"ok": ok, "op": "batch", "results": res}, ok
    try:
        a = handle(req)
        return a, True
    except RequestError as e:
        return {"ok": False, "error": str(e)}, False
    except Exception as e:  # Sage failure: report, do not guess
        return {"ok": False, "error": f"{type(e).__name__}: {e}"}, False


# ----------------------------------------------------------------------------------------------------------- self-test
def _here():
    # sys.argv[0] is this file under `sage -python`, and genus_helper.sage.py (same directory) under `sage`
    return os.path.dirname(os.path.abspath(sys.argv[0]))


def self_test():
    fails = []

    def expect(cond, msg):
        print(("PASS  " if cond else "FAIL  ") + msg)
        if not cond:
            fails.append(msg)

    cert = os.path.join(_here(), "..", "certificates", "K3_ASTRO_COSMO_BOX.json")
    with open(cert, encoding="utf-8") as fh:
        c = json.load(fh)
    gram = c["orbit_lattice_primitive_gram"]
    U = [[0, 1], [1, 0]]

    def blocks(*bs):
        return [list(map(int, r)) for r in block_diagonal_matrix([matrix(ZZ, b) for b in bs]).rows()]

    cand = blocks(U, [[4]], [[4]], [[-8]])
    wrong = blocks(U, [[0, 4], [4, 0]], [[8]])

    a, ok = answer({"op": "genus_of", "gram": gram})
    expect(ok and a["det"] == c["orbit_lattice_det"] and a["smith"] == c["orbit_lattice_smith"]
           and a["signature"] == [int(x) for x in c["orbit_lattice_signature"]] and a["even"] == c["orbit_lattice_even"],
           f"genus_of(cosmo-box Gram): det {a.get('det')}, Smith {a.get('smith')}, signature {a.get('signature')}, "
           f"even {a.get('even')} match the certificate")
    a, ok = answer({"op": "same_genus", "gram1": gram, "gram2": cand})
    expect(ok and a["same_genus"] is True,
           f"cosmo-box Gram has the genus of U+<4>+<4>+<-8> (2-adic {a['genus1']['two_adic'] if ok else '?'})")
    b, okb = answer({"op": "local_symbol", "gram": cand, "p": 2})
    expect(okb and ok and b["canonical_symbol"] == a["genus1"]["local_symbols"][0]["canonical_symbol"],
           "local_symbol(U+<4>+<4>+<-8>, 2) has the same canonical 2-adic symbol")

    # negative control: must come out as NOT the same genus (same det, signature, Smith)
    n, okn = answer({"op": "same_genus", "gram1": gram, "gram2": wrong})
    neg_fired = okn and n["same_genus"] is False
    expect(neg_fired and n["genus2"]["det"] == n["genus1"]["det"] and n["genus2"]["smith"] == n["genus1"]["smith"]
           and n["genus2"]["signature"] == n["genus1"]["signature"] and n["differs_at"] == ["local_symbol_2"],
           f"NEGATIVE CONTROL fails as designed: not the genus of U+U(4)+<8> (same det/Smith/signature; differs at "
           f"{n.get('differs_at')}; 2-adic {n['genus2']['two_adic'] if okn else '?'})")

    # protocol guards
    for bad, why in [({"op": "genus_of", "gram": [[1, 2], [3, 4]]}, "non-symmetric"),
                     ({"op": "genus_of", "gram": [[0, 0], [0, 0]]}, "degenerate"),
                     ({"op": "genus_of", "gram": [[1.5]]}, "non-integer"),
                     ({"op": "local_symbol", "gram": U, "p": 4}, "p not prime"),
                     ({"op": "nope"}, "unknown op")]:
        r, okr = answer(bad)
        expect(not okr and r["ok"] is False, f"refuses {why}: {r.get('error')}")
    bt, okt = answer({"op": "batch", "requests": [{"op": "genus_of", "gram": U}, {"op": "genus_of", "gram": [[0]]}]})
    expect(not okt and bt["results"][0]["ok"] and not bt["results"][1]["ok"], "batch reports per-entry failure")

    print(f"genus_helper self-test: {'FAIL' if fails else 'PASS'} ({len(fails)} failure(s))")
    return 1 if fails else 0


def main(argv):
    if "--self-test" in argv:
        return self_test()
    if "--in" in argv:
        i = argv.index("--in")
        with open(argv[i + 1], encoding="utf-8") as fh:
            text = fh.read()
    else:
        text = sys.stdin.read()
    try:
        req = json.loads(text)
    except ValueError as e:
        out, ok = {"ok": False, "error": f"bad JSON: {e}"}, False
    else:
        out, ok = answer(req)
    sys.stdout.write(json.dumps(out, indent=1, sort_keys=True, ensure_ascii=False) + "\n")
    return 0 if ok else 2


if __name__ == "__main__":
    sys.exit(int(main(sys.argv[1:])))  # int(): under the preparser 0 is a Sage Integer, which sys.exit would print
