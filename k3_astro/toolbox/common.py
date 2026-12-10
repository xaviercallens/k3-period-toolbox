#!/usr/bin/env python3
"""Shared helpers for the K3-Astro cosmology toolbox (k3_astro/toolbox/).

See DESIGN.md section 0.1. This module computes nothing about any operator; it only provides:

* ``expect(cond, label)`` and the module-level list ``FAILS`` (same pattern as every check_k3_astro_*.py);
* ``dump_json(obj, path)``: deterministic certificate writer (indent=1, sort_keys, ensure_ascii=False, trailing newline);
  Fractions become strings; absolute paths inside the object are refused;
* ``guard_out(dir)``: the --out guard; exits 2 for k3_astro/certificates, k3_astro/ outside toolbox/, and the repo root;
* ``canonical_json``, ``spec_sha256(spec)``, ``file_sha256(path)``, ``inputs_sha256(paths)``;
* ``repo_rel(path)``: repo-relative path string for certificates;
* ``load_cert(path, dotted_key)``: reads a value from a certificate; a missing key raises ``CertKeyError`` (never None);
* exact Fraction matrix helpers: ``fr_matrix``, ``identity``, ``transpose``, ``mat_mul``, ``mat_add``, ``mat_scale``,
  ``det``, ``mat_inv``, ``mat_eq``, ``matrix_to_str``.

Exact arithmetic only (fractions.Fraction). No physics.
Self-test: ``python3 common.py --self-test`` (exit 0 iff every check passes, including the negative controls).
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.realpath(__file__))
REPO_ROOT = os.path.realpath(os.path.join(HERE, "..", ".."))
K3_ASTRO = os.path.join(REPO_ROOT, "k3_astro")
TOOLBOX = os.path.join(K3_ASTRO, "toolbox")
CERTIFICATES = os.path.join(K3_ASTRO, "certificates")

FAILS = []


# ----------------------------------------------------------------------------------------------------------------------
# expect / FAILS
# ----------------------------------------------------------------------------------------------------------------------
def expect(cond, label):
    """Print ok/FAIL and record failures in FAILS. Returns bool(cond)."""
    ok = bool(cond)
    print(("ok    " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)
    return ok


# ----------------------------------------------------------------------------------------------------------------------
# paths and the --out guard
# ----------------------------------------------------------------------------------------------------------------------
def _inside(path, parent):
    """True iff realpath `path` equals `parent` or lies below it."""
    return path == parent or path.startswith(parent.rstrip(os.sep) + os.sep)


def out_refusal(d):
    """Return a refusal reason (str) for an --out directory, or None if it is acceptable."""
    if d is None or str(d).strip() == "":
        return "--out is required (no default)"
    p = os.path.realpath(os.path.abspath(os.path.expanduser(str(d))))
    if p == REPO_ROOT:
        return "--out resolves to the repository root"
    if _inside(p, CERTIFICATES):
        return "--out resolves inside k3_astro/certificates/"
    if _inside(p, K3_ASTRO) and not _inside(p, TOOLBOX):
        return "--out resolves inside k3_astro/ outside k3_astro/toolbox/"
    return None


def guard_out(d):
    """Check an --out directory; exit 2 if forbidden, else create it and return its realpath."""
    reason = out_refusal(d)
    if reason is not None:
        sys.stderr.write("REFUSED (exit 2): %s: %r\n" % (reason, d))
        sys.exit(2)
    p = os.path.realpath(os.path.abspath(os.path.expanduser(str(d))))
    os.makedirs(p, exist_ok=True)
    return p


def repo_rel(path):
    """Repo-relative path (POSIX separators) for a path inside the repo; raises ValueError otherwise."""
    p = os.path.realpath(os.path.abspath(str(path)))
    if not _inside(p, REPO_ROOT):
        raise ValueError("path is outside the repository: %r" % (path,))
    return os.path.relpath(p, REPO_ROOT).replace(os.sep, "/")


def repo_path(rel):
    """Absolute path from a repo-relative path (absolute paths are returned unchanged)."""
    rel = str(rel)
    return rel if os.path.isabs(rel) else os.path.join(REPO_ROOT, rel)


# ----------------------------------------------------------------------------------------------------------------------
# deterministic JSON
# ----------------------------------------------------------------------------------------------------------------------
def _jsonable(obj):
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, dict):
        out = {}
        for k, v in obj.items():
            if not isinstance(k, str):
                k = str(k)
            out[k] = _jsonable(v)
        return out
    if isinstance(obj, (list, tuple)):
        return [_jsonable(v) for v in obj]
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return obj
    if isinstance(obj, float):
        raise TypeError("float in certificate (exact arithmetic only): %r" % (obj,))
    raise TypeError("not JSON-serialisable for a certificate: %r (%s)" % (obj, type(obj).__name__))


_ABS_MARKERS = tuple(sorted({REPO_ROOT, os.path.realpath(os.path.expanduser("~")), "/home/", "/tmp/"}))


def _check_no_abs_paths(obj, where="$"):
    if isinstance(obj, str):
        for m in _ABS_MARKERS:
            if m in obj:
                raise ValueError("absolute path in certificate at %s: %r" % (where, obj))
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_abs_paths(k, where + "{key}")
            _check_no_abs_paths(v, where + "." + str(k))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_no_abs_paths(v, "%s[%d]" % (where, i))


def dumps_json(obj):
    """Deterministic certificate text: indent=1, sort_keys, ensure_ascii=False, trailing newline."""
    o = _jsonable(obj)
    _check_no_abs_paths(o)
    return json.dumps(o, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def dump_json(obj, path):
    """Write a deterministic certificate to `path` (UTF-8, LF). Returns the text written."""
    text = dumps_json(obj)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    return text


def canonical_json(obj):
    """Canonical compact JSON used for hashing (sort_keys, no spaces, ensure_ascii=False)."""
    return json.dumps(_jsonable(obj), sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def spec_sha256(spec):
    """sha256 hex of the canonical JSON of a spec (a dict, or a path to a JSON file)."""
    if isinstance(spec, (str, os.PathLike)):
        with open(spec, encoding="utf-8") as fh:
            spec = json.load(fh)
    return hashlib.sha256(canonical_json(spec).encode("utf-8")).hexdigest()


def file_sha256(path):
    """sha256 hex of the raw bytes of a file."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def inputs_sha256(paths):
    """{name: sha256} for upstream certificates; name = repo-relative path if inside the repo, else the basename."""
    out = {}
    for p in paths:
        try:
            name = repo_rel(p)
        except ValueError:
            name = os.path.basename(str(p))
        out[name] = file_sha256(p)
    return out


# ----------------------------------------------------------------------------------------------------------------------
# certificate reading with dotted keys
# ----------------------------------------------------------------------------------------------------------------------
class CertKeyError(KeyError):
    """A dotted key is missing from a certificate (never silently None)."""


def _split_dotted(key):
    """Split on '.' outside brackets. 'levels.6.groups[atkin_lehner_added=[3]].index_in_T'."""
    parts, buf, depth = [], [], 0
    for ch in key:
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth < 0:
                raise CertKeyError("unbalanced ']' in key %r" % key)
        if ch == "." and depth == 0:
            parts.append("".join(buf))
            buf = []
        else:
            buf.append(ch)
    if depth != 0:
        raise CertKeyError("unbalanced '[' in key %r" % key)
    parts.append("".join(buf))
    if any(p == "" for p in parts):
        raise CertKeyError("empty component in key %r" % key)
    return parts


_SEG = re.compile(r"^([^\[\]]*)((?:\[.*\])?)$")


def _split_brackets(s):
    """'[a=[3]][0]' -> ['a=[3]', '0']."""
    out, i = [], 0
    while i < len(s):
        if s[i] != "[":
            raise CertKeyError("bad selector syntax %r" % s)
        depth, j = 0, i
        while j < len(s):
            if s[j] == "[":
                depth += 1
            elif s[j] == "]":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        out.append(s[i + 1:j])
        i = j + 1
    return out


def _step(node, tok, full):
    if isinstance(node, dict):
        if tok in node:
            return node[tok]
        raise CertKeyError("key %r missing (in %r)" % (tok, full))
    if isinstance(node, list):
        if re.fullmatch(r"-?\d+", tok):
            i = int(tok)
            if -len(node) <= i < len(node):
                return node[i]
            raise CertKeyError("index %d out of range (in %r)" % (i, full))
        raise CertKeyError("non-integer index %r into a list (in %r)" % (tok, full))
    raise CertKeyError("cannot descend into %s with %r (in %r)" % (type(node).__name__, tok, full))


def _select(node, sel, full):
    if re.fullmatch(r"-?\d+", sel.strip()):
        return _step(node, sel.strip(), full)
    if "=" not in sel:
        raise CertKeyError("bad selector %r (in %r)" % (sel, full))
    field, raw = sel.split("=", 1)
    field = field.strip()
    try:
        want = json.loads(raw)
    except ValueError:
        want = raw
    if not isinstance(node, list):
        raise CertKeyError("selector %r applied to a non-list (in %r)" % (sel, full))
    hits = [x for x in node if isinstance(x, dict) and field in x and x[field] == want]
    if len(hits) != 1:
        raise CertKeyError("selector %r matched %d entries, need exactly 1 (in %r)" % (sel, len(hits), full))
    return hits[0]


def get_dotted(obj, dotted_key):
    """Resolve a dotted key with list indices and [field=json] selectors; raise CertKeyError if missing."""
    node = obj
    for comp in _split_dotted(dotted_key):
        m = _SEG.match(comp)
        if m is None:
            raise CertKeyError("bad key component %r (in %r)" % (comp, dotted_key))
        head, tail = m.group(1), m.group(2)
        if head != "":
            node = _step(node, head, dotted_key)
        for sel in _split_brackets(tail):
            node = _select(node, sel, dotted_key)
    return node


def load_cert(path, dotted_key=None):
    """Load a certificate (repo-relative or absolute path) and return the value at `dotted_key` (whole object if None).

    A missing file raises FileNotFoundError; a missing key raises CertKeyError. Never returns None for a missing key.
    """
    with open(repo_path(path), encoding="utf-8") as fh:
        obj = json.load(fh)
    if dotted_key is None:
        return obj
    try:
        return get_dotted(obj, dotted_key)
    except CertKeyError as e:
        raise CertKeyError("%s: %s" % (path, e.args[0] if e.args else dotted_key)) from None


# ----------------------------------------------------------------------------------------------------------------------
# exact Fraction matrices
# ----------------------------------------------------------------------------------------------------------------------
def fr(v):
    """Exact Fraction from int / Fraction / str ('1/100', '-24'); floats refused."""
    if isinstance(v, float):
        raise TypeError("float refused (exact arithmetic only): %r" % (v,))
    if isinstance(v, bool):
        raise TypeError("bool is not a number here: %r" % (v,))
    return v if isinstance(v, Fraction) else Fraction(str(v).strip())


def fr_matrix(M):
    """Rectangular list-of-lists -> list-of-lists of Fraction (entries may be int, str or Fraction)."""
    rows = [[fr(v) for v in row] for row in M]
    if rows and any(len(r) != len(rows[0]) for r in rows):
        raise ValueError("ragged matrix")
    return rows


def identity(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def transpose(A):
    return [list(r) for r in zip(*A)] if A else []


def mat_mul(A, B):
    if A and len(A[0]) != len(B):
        raise ValueError("shape mismatch in mat_mul")
    Bt = transpose(B)
    return [[sum((a * b for a, b in zip(r, c)), Fraction(0)) for c in Bt] for r in A]


def mat_add(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(c, A):
    c = fr(c)
    return [[c * a for a in r] for r in A]


def mat_eq(A, B):
    return len(A) == len(B) and all(len(ra) == len(rb) and all(fr(a) == fr(b) for a, b in zip(ra, rb))
                                    for ra, rb in zip(A, B))


def det(A):
    """Exact determinant by Gaussian elimination over Q."""
    M = fr_matrix(A)
    n = len(M)
    if any(len(r) != n for r in M):
        raise ValueError("det of a non-square matrix")
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            if f:
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d


def mat_inv(A):
    """Exact inverse over Q (Gauss–Jordan); raises ZeroDivisionError if singular."""
    M = fr_matrix(A)
    n = len(M)
    aug = [M[i] + identity(n)[i] for i in range(n)]
    for c in range(n):
        p = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if p is None:
            raise ZeroDivisionError("singular matrix")
        aug[c], aug[p] = aug[p], aug[c]
        piv = aug[c][c]
        aug[c] = [x / piv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                f = aug[r][c]
                aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
    return [row[n:] for row in aug]


def matrix_to_str(A):
    """Matrix of Fractions -> list of lists of strings (JSON form used in certificates)."""
    return [[str(fr(v)) for v in r] for r in A]


# ----------------------------------------------------------------------------------------------------------------------
# self-test
# ----------------------------------------------------------------------------------------------------------------------
def self_test():
    del FAILS[:]
    tmp = tempfile.mkdtemp(prefix="tbx_common_")
    try:
        # guard_out: temp dir accepted; toolbox subdir accepted
        expect(out_refusal(tmp) is None, "guard_out accepts a fresh temp dir")
        expect(guard_out(os.path.join(tmp, "sub")) == os.path.realpath(os.path.join(tmp, "sub"))
               and os.path.isdir(os.path.join(tmp, "sub")), "guard_out creates and returns an accepted dir")
        expect(out_refusal(os.path.join(TOOLBOX, "_out_probe")) is None,
               "guard_out accepts a path under k3_astro/toolbox/ (decision only, nothing created)")
        # forbidden paths: decision function, then the real exit code in a subprocess
        forbidden = [
            ("k3_astro/certificates", "certificates (repo-relative)"),
            (os.path.join(CERTIFICATES, "x", "y"), "below certificates"),
            (os.path.join(TOOLBOX, "..", "certificates"), "certificates via toolbox/.."),
            (K3_ASTRO, "k3_astro itself"),
            (os.path.join(K3_ASTRO, "independent"), "k3_astro/independent"),
            (REPO_ROOT, "repo root"),
            (os.path.join(TOOLBOX, ".."), "toolbox/.. = k3_astro"),
            ("", "empty --out"),
        ]
        # make relative probes relative to the repo root (subprocess cwd below)
        for d, label in forbidden:
            rp = d if (d == "" or os.path.isabs(d)) else os.path.join(REPO_ROOT, d)
            expect(out_refusal(rp) is not None, "guard_out refuses: " + label)
        # symlink escaping into certificates must be refused too
        link = os.path.join(tmp, "link_to_certs")
        os.symlink(CERTIFICATES, link)
        expect(out_refusal(link) is not None, "guard_out refuses a symlink that resolves into certificates/")
        # NEGATIVE CONTROL: guard_out('k3_astro/certificates') must exit 2 (real process exit code)
        code = ("import sys; sys.path.insert(0, %r); import common; common.guard_out('k3_astro/certificates'); "
                "sys.exit(0)" % HERE)
        rc = subprocess.run([sys.executable, "-c", code], cwd=REPO_ROOT,
                            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
        expect(rc == 2, "NEGATIVE CONTROL guard_out('k3_astro/certificates') exits 2 (got %d)" % rc)
        code_ok = ("import sys; sys.path.insert(0, %r); import common; common.guard_out(%r); sys.exit(0)"
                   % (HERE, os.path.join(tmp, "ok")))
        rc_ok = subprocess.run([sys.executable, "-c", code_ok], cwd=REPO_ROOT,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
        expect(rc_ok == 0, "guard_out(temp) exits 0 in a subprocess (got %d)" % rc_ok)

        # dump_json: byte-identical across two runs, and across two different insertion orders
        obj1 = {"b": [Fraction(1, 3), 2, "-24"], "a": {"z": True, "é": None, "m": [[Fraction(-2), Fraction(5, 7)]]},
                "path": "k3_astro/certificates/K3_ASTRO_QUARTIC_MONODROMY.json"}
        obj2 = {"path": obj1["path"], "a": {"m": obj1["a"]["m"], "é": None, "z": True}, "b": list(obj1["b"])}
        p1, p2, p3 = (os.path.join(tmp, n) for n in ("one.json", "two.json", "three.json"))
        dump_json(obj1, p1)
        dump_json(obj1, p2)
        dump_json(obj2, p3)
        b1, b2, b3 = (open(p, "rb").read() for p in (p1, p2, p3))
        expect(b1 == b2, "dump_json byte-identical across two runs")
        expect(b1 == b3, "dump_json byte-identical across key insertion orders")
        expect(file_sha256(p1) == file_sha256(p2), "file_sha256 equal for identical dumps")
        expect(b1.endswith(b"\n") and not b1.endswith(b"\n\n"), "dump_json ends with exactly one newline")
        expect(b'"1/3"' in b1 and "é".encode("utf-8") in b1, "Fractions as strings, ensure_ascii=False")
        expect(b1.startswith(b'{\n "a"'), "indent=1 and sort_keys")
        # absolute paths and floats are refused
        for bad, label in (({"p": os.path.join(REPO_ROOT, "k3_astro")}, "absolute repo path"),
                           ({"p": "/tmp/x"}, "absolute /tmp path"),
                           ({"x": 0.5}, "float")):
            try:
                dumps_json(bad)
                expect(False, "dump_json refuses " + label)
            except (ValueError, TypeError):
                expect(True, "dump_json refuses " + label)

        # spec_sha256: order-independent, content-sensitive, path == dict
        s1 = {"spec_version": 1, "name": "x", "c": ["1/100", [0, 1]]}
        s2 = {"c": ["1/100", [0, 1]], "name": "x", "spec_version": 1}
        expect(spec_sha256(s1) == spec_sha256(s2), "spec_sha256 independent of key order")
        expect(spec_sha256(s1) != spec_sha256(dict(s1, name="y")), "spec_sha256 changes with content")
        sp = os.path.join(tmp, "spec.json")
        with open(sp, "w", encoding="utf-8") as fh:
            json.dump(s2, fh, indent=4)
        expect(spec_sha256(sp) == spec_sha256(s1), "spec_sha256(path) == spec_sha256(dict)")
        expect(len(spec_sha256(s1)) == 64, "spec_sha256 is a sha256 hex digest")
        ins = inputs_sha256([p1])
        expect(list(ins.values()) == [file_sha256(p1)] and list(ins) == ["one.json"],
               "inputs_sha256 outside the repo keys by basename")

        # repo_rel
        expect(repo_rel(os.path.join(CERTIFICATES, "A.json")) == "k3_astro/certificates/A.json", "repo_rel")
        try:
            repo_rel(tmp)
            expect(False, "repo_rel refuses a path outside the repo")
        except ValueError:
            expect(True, "repo_rel refuses a path outside the repo")

        # load_cert on an existing certificate (read only) and on a temp fixture
        olm = "k3_astro/certificates/K3_ASTRO_ORBIT_LATTICE_MODEL.json"
        if os.path.exists(repo_path(olm)):
            whole = load_cert(olm)
            groups6 = whole["levels"]["6"]["groups"]
            want = [g for g in groups6 if g.get("atkin_lehner_added") == [3]]
            got = load_cert(olm, "levels.6.groups[atkin_lehner_added=[3]].index_in_T")
            expect(len(want) == 1 and got == want[0]["index_in_T"],
                   "load_cert selector agrees with direct indexing on ORBIT_LATTICE_MODEL")
            expect(load_cert(olm, "levels.6.groups.0") == groups6[0], "load_cert integer list index")
        else:
            expect(True, "ORBIT_LATTICE_MODEL certificate absent: selector test done on the fixture only")
        fx = {"a": {"b": [{"k": [1], "v": "7"}, {"k": [2], "v": None}]}, "n.dot": 1}
        fp = os.path.join(tmp, "fx.json")
        dump_json(fx, fp)
        expect(load_cert(fp, "a.b[k=[1]].v") == "7", "load_cert selector on fixture")
        expect(load_cert(fp, "a.b.1.v") is None, "load_cert returns an explicit null value as None (key present)")
        expect(load_cert(fp, "a.b[-1].k") == [2], "load_cert bracket integer index")
        # NEGATIVE CONTROL: a missing dotted key must raise, not return None
        for missing in ("a.c", "a.b.5", "a.b[k=[3]].v", "a.b.0.w", "zzz", "a.b.0.v.deeper"):
            try:
                r = load_cert(fp, missing)
                expect(False, "NEGATIVE CONTROL missing key %r raises (returned %r)" % (missing, r))
            except CertKeyError:
                expect(True, "NEGATIVE CONTROL missing key %r raises CertKeyError" % missing)
        if os.path.exists(repo_path(olm)):
            try:
                load_cert(olm, "levels.6.groups[atkin_lehner_added=[5]].index_in_T")
                expect(False, "NEGATIVE CONTROL missing selector on a real certificate raises")
            except CertKeyError:
                expect(True, "NEGATIVE CONTROL missing selector on a real certificate raises")
        expect(issubclass(CertKeyError, KeyError), "CertKeyError is a KeyError")

        # Fraction matrices
        A = fr_matrix([[2, "1/2", 0], ["-3", 1, 4], [0, 5, "7/3"]])
        expect(all(isinstance(x, Fraction) for r in A for x in r), "fr_matrix gives Fractions")
        dA = det(A)
        # cofactor expansion along row 0, written out independently of det()
        cof = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
               - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
               + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
        expect(dA == cof, "det agrees with cofactor expansion")
        Ai = mat_inv(A)
        expect(mat_eq(mat_mul(A, Ai), identity(3)) and mat_eq(mat_mul(Ai, A), identity(3)), "mat_inv is a 2-sided inverse")
        expect(det(mat_mul(A, A)) == dA * dA, "det multiplicative on A*A")
        expect(mat_eq(transpose(transpose(A)), A), "transpose involutive")
        expect(det([[1, 2], [2, 4]]) == 0, "singular det = 0")
        try:
            mat_inv([[1, 2], [2, 4]])
            expect(False, "mat_inv refuses a singular matrix")
        except ZeroDivisionError:
            expect(True, "mat_inv refuses a singular matrix")
        try:
            fr_matrix([[0.5]])
            expect(False, "fr_matrix refuses floats")
        except TypeError:
            expect(True, "fr_matrix refuses floats")
        expect(matrix_to_str(mat_scale("1/2", A))[0] == ["1", "1/4", "0"], "mat_scale + matrix_to_str")
        expect(mat_eq(mat_add(A, mat_scale(-1, A)), [[0] * 3] * 3), "mat_add / mat_scale")

        # expect() itself records failures (checked on a private copy, then restored)
        saved = list(FAILS)
        r = expect(False, "(intentional) expect records a failure")
        recorded = (r is False and FAILS[-1] == "(intentional) expect records a failure")
        del FAILS[:]
        FAILS.extend(saved)
        expect(recorded, "expect() returns False and appends to FAILS")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("common.py self-test: %s (%d failure(s))" % ("PASS" if not FAILS else "FAIL", len(FAILS)))
    return 0 if not FAILS else 1


if __name__ == "__main__":
    if "--self-test" in sys.argv[1:]:
        sys.exit(self_test())
    sys.stderr.write("usage: python3 common.py --self-test\n")
    sys.exit(2)
