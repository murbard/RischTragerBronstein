#!/usr/bin/env python3
# Derived from juniper-here/verified-risch, https://github.com/juniper-here/verified-risch,
# file scripts/dep_scan.py at commit 5094a236c4c65b759959521ecb2a87473c540e43.
# Copyright 2026 the verified-risch authors (juniper-here).
# Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE at the repository root).
# Modified in this repository (RischTragerBronstein): scans this library's own sources
# (RischTragerBronstein/, Main.lean) instead of a downstream library and its dependencies; also
# looks for `sorry`, `native_decide` and `opaque`; findings at the places listed in
# scripts/audit/known.txt are reported as known, the rest fail; writes scripts/audit/headline.txt
# from the README status table and then runs scripts/audit/Axioms.lean (the Lean half).
"""One command for the audit of the library: `python3 scripts/audit/audit.py [--no-lean]`.

1. Source scan (outside comments) of every .lean file under RischTragerBronstein/ and of
   Main.lean for `sorry`, `native_decide`, axiom declarations, `@[implemented_by]`,
   `@[extern]`, `unsafe`, `partial` and `opaque`. A finding is "known" if its file and token
   are listed in scripts/audit/known.txt (lines `path token reason`); other findings fail.
2. headline.txt: the theorem names of the third column of the README status table, plus the
   extra names of scripts/audit/headline-extra.txt.
3. `lake env lean` on a copy of scripts/audit/Axioms.lean (written to .lake/audit/AxiomsRun.lean)
   that imports every module of RischTragerBronstein.lean whose .olean exists, on the BUILT tree (the library must be built;
   never run a plain `lake build` for this): the axioms of every declaration of the library, in
   one pass; see that file. Expect several GB of memory and some minutes.
Exit status 0 iff no unknown finding and the Lean half prints AUDIT OK.
"""
import functools, os, re, subprocess, sys

print = functools.partial(print, flush=True)  # partial output survives a time limit

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
HERE = os.path.join(ROOT, "scripts", "audit")
TOKENS = {
    "sorry": re.compile(r"\bsorry\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "axiom": re.compile(r"^\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*axiom\s"),
    "implemented_by": re.compile(r"@\[[^\]]*\bimplemented_by\b"),
    "extern": re.compile(r"@\[[^\]]*\bextern\b"),
    "unsafe": re.compile(r"\bunsafe\s+(def|instance|abbrev|inductive|structure)\b|^\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*unsafe\s"),
    "partial": re.compile(r"\bpartial\s+(def|instance|abbrev)\b"),
    "opaque": re.compile(r"^\s*(@\[[^\]]*\]\s*)?(private\s+|protected\s+|noncomputable\s+)*opaque\s"),
}


def strip_comments(src):
    """Blank out comments (nested block comments too) and string literals, keeping line breaks."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        c = src[i]
        if depth:
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""' + "\n" * src.count("\n", i, j + 1)); i = j + 1; continue
        out.append(c); i += 1
    return "".join(out)


def known_list():
    k = set()
    p = os.path.join(HERE, "known.txt")
    if os.path.exists(p):
        for line in open(p, encoding="utf-8"):
            line = line.strip()
            if line and not line.startswith("#"):
                path, tok = line.split()[:2]
                k.add((path, tok))
    return k


def scan():
    files = [os.path.join(ROOT, "Main.lean")]
    for dp, _, fs in os.walk(os.path.join(ROOT, "RischTragerBronstein")):
        files += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    known, found = known_list(), []
    for p in sorted(files):
        rel = os.path.relpath(p, ROOT)
        src = strip_comments(open(p, encoding="utf-8").read())
        for i, line in enumerate(src.split("\n"), 1):
            for tok, rx in TOKENS.items():
                if rx.search(line):
                    found.append((rel, i, tok, line.strip()[:120]))
    unknown = [f for f in found if (f[0], f[2]) not in known]
    print("source scan: %d files, %d findings, %d at known places, %d unknown"
          % (len(files), len(found), len(found) - len(unknown), len(unknown)))
    for f in found:
        print("  %s %s:%d %s: %s" % ("known  " if f not in unknown else "UNKNOWN", f[0], f[1], f[2], f[3]))
    return not unknown


def headline():
    lines = open(os.path.join(ROOT, "README.md"), encoding="utf-8").read().split("\n")
    names, on = [], False
    for line in lines:
        if line.startswith("## Status"):
            on = True; continue
        if on and line.startswith("## "):
            break
        if on and line.startswith("|") and not line.startswith("|---"):
            cols = [c for c in line.split("|")]
            if len(cols) >= 4:
                for nm in re.findall(r"`([A-Za-z][A-Za-z0-9_.']*)`", cols[3]):
                    if "_" in nm and nm not in names:
                        names.append(nm)
    extra = os.path.join(HERE, "headline-extra.txt")
    if os.path.exists(extra):
        for line in open(extra, encoding="utf-8"):
            nm = line.split("#")[0].strip()
            if nm and nm not in names:
                names.append(nm)
    with open(os.path.join(HERE, "headline.txt"), "w") as f:
        f.write("# generated by scripts/audit/audit.py from the README status table and headline-extra.txt\n")
        f.write("\n".join(names) + "\n")
    print("headline names: %d" % len(names))


def main():
    ok = scan()
    headline()
    if "--no-lean" in sys.argv:
        sys.exit(0 if ok else 1)
    # import every module of the root file whose .olean exists (examples too heavy to build on a
    # given machine are reported as not audited instead of failing the import)
    mods = [l.split()[1] for l in open(os.path.join(ROOT, "RischTragerBronstein.lean"), encoding="utf-8")
            if l.startswith("import ")]
    lib = os.path.join(ROOT, ".lake", "build", "lib", "lean")
    has = lambda m: os.path.exists(os.path.join(lib, *m.split(".")) + ".olean")
    deps_memo = {}

    def usable(m, stack=()):
        # the .olean of m and of every RischTragerBronstein module it imports, transitively
        if m in deps_memo:
            return deps_memo[m]
        ok = has(m)
        src = os.path.join(ROOT, *m.split(".")) + ".lean"
        if ok and os.path.exists(src) and m not in stack:
            for line in open(src, encoding="utf-8"):
                if line.startswith("import RischTragerBronstein."):
                    if not usable(line.split()[1], stack + (m,)):
                        ok = False
                        break
        deps_memo[m] = ok
        return ok
    clo_memo = {}

    def closure(m):
        # the RischTragerBronstein modules imported by m, transitively
        if m not in clo_memo:
            clo_memo[m] = set()
            src = os.path.join(ROOT, *m.split(".")) + ".lean"
            acc = set()
            if os.path.exists(src):
                for line in open(src, encoding="utf-8"):
                    if line.startswith("import RischTragerBronstein."):
                        d = line.split()[1]
                        acc.add(d); acc |= closure(d)
            clo_memo[m] = acc
        return clo_memo[m]
    sys.setrecursionlimit(100000)
    built = [m for m in mods if usable(m)]
    missing = [m for m in mods if m not in built]
    print("modules of RischTragerBronstein.lean: %d, built with all imports: %d, NOT BUILT or importing an unbuilt module (not audited): %d"
          % (len(mods), len(built), len(missing)))
    for m in missing:
        print("  not built: " + m)
    body = open(os.path.join(HERE, "Axioms.lean"), encoding="utf-8").read()
    assert "\nimport RischTragerBronstein\n" in body
    run = os.path.join(ROOT, ".lake", "audit", "AxiomsRun.lean")
    os.makedirs(os.path.dirname(run), exist_ok=True)
    # Two example modules may declare the same name (they are never imported together except by
    # the root file): such a module is set aside and audited in a later run of its own.
    pending, deferred, lean_ok, rounds = built, [], True, 0
    while pending:
        rounds += 1
        text = body.replace("\nimport RischTragerBronstein\n",
                            "\n" + "".join("import %s\n" % m for m in pending), 1)
        open(run, "w", encoding="utf-8").write(text)
        p = subprocess.run(["lake", "env", "lean", run], cwd=ROOT, capture_output=True, text=True)
        out = p.stdout + p.stderr
        m = re.search(r"import (\S+) failed, environment already contains '([^']+)' from (\S+)", out)
        if m and rounds < 50:
            print("run %d: %s and %s both declare %s: %s and its importers deferred to a later run"
                  % (rounds, m.group(1), m.group(3), m.group(2), m.group(1)))
            c = m.group(1)
            moved = [x for x in pending if x == c or c in closure(x)]
            pending = [x for x in pending if x not in moved]
            deferred += moved
            continue
        print("run %d (%d modules):" % (rounds, len(pending)))
        print(out)
        lean_ok = lean_ok and p.returncode == 0 and "AUDIT OK" in out
        pending, deferred = deferred, []
    if missing:
        print("WARNING: %d modules not built, not audited (see above)" % len(missing))
    ok = ok and lean_ok
    print("AUDIT", "PASSED" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
