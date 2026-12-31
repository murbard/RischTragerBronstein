#!/usr/bin/env python3
"""Portable version of scripts/bench.sh (no GNU timeout / date needed):
   usage: scripts/bench.py [time limit per formula in seconds, default 20] [test file]
          [--total | --ref | --nocert] [--strict] [--compare <earlier output of this script>]
          [--old-lines] [--reasons <file>] [--record <file>]
Runs every vector of the test file through the `rtb` executable and reports the answer, whether
it is the expected one, its grade, the wall time, and the counts. `--total`: the
strict mode; `--ref`: the value of the verified function `Uni.uDecide`, without certificates
(the vectors outside its class are counted apart); `--nocert`: the same without any certificate
search or certificate data, the total deciders alone (`refText s false false`).

(a203) The answer is read from the answer line alone (`verdict`): `rtb` prints the head
`∫ <input> dx`, then the lines of the answer, each indented by two spaces (`Main.lean`, `answer`):
readings and the integrand (`read as …`, `integrand = …`), then one line that starts with a fixed
word — `elementary`, `not elementary`, `outside the class`, `no answer`, `unsupported`,
`parse error` — then the antiderivative, the certificate tags `[…]` and the notes; the sub-answers
(terms of a sum, the branch of the other sign of a radical) are indented further. The first such
line of the answer block is the verdict; no other text counts. The classification of the
harness before a203 (any line not bracketed containing the words, `old_verdict`) is still
computed: the vectors whose class changes are listed before the summary (`changed …`).

(a266) What the run reports beyond the word.

* The status of a vector: `ok` (the verdict is the label), `WRONG` (the other verdict), `SLOW`
  (time limit of the harness), `NOANS` (`no answer`), `REJECT` (`unsupported`, `parse error`, or no
  verdict line at all), `outside` (`outside the class`), `CRASH` (return code not 0, whatever was
  printed), `STDERR` (return code 0 and text on the standard error: a Lean `panic!` prints there
  and goes on with a default value, so the answer is not counted). `CRASH` and `STDERR` are
  followed by a line `detail   …` with the return code and the first line of the standard error.
* The GRADE of an answer with a verdict (`grade`, the exact rules are in its docstring), from the
  strongest to the weakest: A a theorem on the input as typed (with a certified antiderivative
  when elementary); B the same, elementary without a certified antiderivative; C under a stated
  hypothesis or under the axiom of Schanuel; D for a reading that the tool states and does not
  prove (change of variable, unverified reading, numerical link, sign branch); U no tag (must
  be 0). The grade is the third column of the line of a vector (`-` when there is no verdict);
  `--old-lines` prints the lines without it (the format before a266).
* The summary: the number of vectors, the mode, the counts of each status, the grades of the ok
  answers for E and N apart, the reasons. The last three lines are the ones of the harness before
  a266, unchanged in wording and in the way they are counted (the middle one counts every output
  that contains `[certified`, hypothesis tags and answers not ok included: read the grade lines).
* The exit status: 0; 1 when a vector is WRONG, CRASH or STDERR, or a verdict has no tag; 2 for
  a usage error (unknown flag, bad limit, missing file or executable, malformed test line);
  3 with `--strict` when a vector is not ok (time limit, no answer, unsupported, outside the
  class); 4 with `--compare` when the run regresses against the earlier one. The smallest
  applicable value is returned.
* `--compare <file>`: `<file>` is the output of an earlier run (a baseline, with or without the
  grade column). Every vector whose label, status or grade differs is listed (`regress`,
  `improve`, `differ`), and the vectors that are in one run only (`missing`, `new`). A
  regression: an ok answer lost, a grade lowered (or, at the same grade, the certified
  antiderivative lost: reason `noanti`), a new WRONG / CRASH / STDERR / SLOW, a changed label, a
  vector of the earlier run that is missing.
* Only `--total`, `--ref`, `--nocert` (at most one) are passed to `rtb`; any other flag is an
  error (before a266 every `--x` was passed on and answered by `rtb` as a formula).

(a273) The grade line of the tool. `rtb` now ends every answer that has a verdict with one
top-level line `[grade: A]`, `[grade: B]`, `[grade: C <names>]` or `[grade: D <reasons>]`
(`CLI/Grade273.lean`, `a273Close`; names and reasons separated by commas, without spaces).
When that line is there the grade and the reasons are read from it (`grade_line`) and nothing
else of the answer is interpreted; when it is not (an older executable), the rules of a266 on the
prose are used (`grade`). The summary says how many grades came from each source. The tool is
stricter than the prose rules: it also grades D a `[certified …]` tag that does not say that its
theorem is applied to the parsed input (`object:<name>`), a tag that names another object
(`tag:<kind>`), and a reading line not followed by `[reading proved: …]` (`reading:<kind>`).

* The exit status of `rtb` is 2 when an input does not parse (a273): such a vector is `REJECT`
  (counted under `parse error`), not `CRASH`; any other non-zero status is a `CRASH`.
* `--reasons <file>`: writes a table (tab separated: count, count among E, count among N,
  reason, an example) of the reasons of the ok answers of grade D, the most frequent first.
* `--record <file>`: writes one JSON line per vector (`want`, `f`, `out`, `err`, `rc`, `dt`)."""
import subprocess, sys, time, os, re

# the fixed words of the answer line, in the order they are tested ("not elementary" before
# "elementary"); each must end the line or be followed by a character that is not a letter
VERDICTS = (("not elementary", "N"), ("elementary", "E"), ("outside the class", "OUTSIDE"),
            ("no answer", "NOANS"), ("unsupported", "REJECT"), ("parse error", "REJECT"))


def verdict_word(out):
    """The fixed word that starts the first verdict line of the answer block (indented by exactly
    two spaces), and its class; `(None, "REJECT")` when there is none."""
    for l in out.splitlines():
        if not l.startswith("  ") or l.startswith("   "):
            continue
        t = l[2:]
        for w, v in VERDICTS:
            if t.startswith(w) and (len(t) == len(w) or not t[len(w)].isalpha()):
                return w, v
    return None, "REJECT"


def verdict(out):
    """The class of the answer: the first line of the answer block (indented by exactly two
    spaces) that starts with one of the fixed words; REJECT when there is none."""
    return verdict_word(out)[1]


def old_verdict(out):
    """The classification of the harness before a203 (any line not bracketed containing the
    words), kept to report the vectors whose class changes."""
    ans = "\n".join(l for l in out.splitlines() if not l.strip().startswith("["))
    if "outside the class" in ans: return "OUTSIDE"
    if "not elementary" in ans: return "N"
    if "elementary" in ans: return "E"
    if "no answer" in ans: return "NOANS"
    return "REJECT"


def answer_line(out):
    """The answer line itself, shortened (for the list of changed classifications)."""
    for l in out.splitlines():
        if l.startswith("  ") and not l.startswith("   ") and not l.startswith("  integrand") \
                and not l.startswith("  read as") and not l.startswith("  ["):
            return l[2:][:160]
    return "(no answer line)"


ANTI = ("[certified: decision and antiderivative", "[certified antiderivative:")


def has_anti(out):
    """(a232) Does an elementary answer come with its antiderivative? A tag of `ANTI` on the
    answer itself (indented by two spaces). When the answer is a sum of parts decided apart
    (`  part k: <expr>: elementary`, the lines of a part indented by four spaces), a tag inside
    a part covers that part alone: the answer is complete only if every part has one, or the
    answer itself has one. (Before a232 a tag anywhere counted, so a sum with the
    antiderivative of one part was counted complete.)"""
    top, parts, cur = False, [], None
    for l in out.splitlines():
        if l.startswith("  part ") and l.rstrip().endswith(": elementary"):
            cur = [False]
            parts.append(cur)
        elif l.startswith("    ") and cur is not None:
            if any(t in l for t in ANTI):
                cur[0] = True
        else:
            if l.startswith("  ") and not l.startswith("   "):
                cur = None
            if cur is None and any(t in l for t in ANTI):
                top = True
    return top or (bool(parts) and all(p[0] for p in parts))


# (a259) the lines that carry the theorem behind a verdict, or state the change of variable or
# the unverified reading it is applied after (`a259TagPrefixes`, CLI/Verdict259.lean); a verdict
# without any of them at the top level of the answer is counted (`untagged`; must be 0: the tool
# refuses such an answer, `a259Gate`)
TAGS = ("[certified", "[after the change of variable", "[unverified reading")


def has_tag(out):
    return any(l.startswith("  ") and not l.startswith("   ") and l[2:].startswith(TAGS)
               for l in out.splitlines())


# ---------------------------------------------------------------------------------------------
# (a266) the grade of an answer

GRADES = "ABCDU"                       # from the strongest to the weakest
RANK = {g: len(GRADES) - i for i, g in enumerate(GRADES)}

# the top-level lines that open a block of deeper lines which is not part of the answer graded:
# the display of the tool's own answer after a certified one (`a259Prefer`), and the answer for
# the other value of a radical (`Main.lean`, "branch where …"; read by `branch_reason`)
DISPLAY_OPENER = "(the answer of the tool by its own substitutions and readings"
BRANCH_OPENER = "branch where"

HYP_TAG = re.compile(r"\[certified decision(?: in the function semantics| on the reading)? under ")
HYP_TEXT = re.compile(r"under the (?:named )?hypothes[ie]s|a hypothesis of the theorem"
                      r"|(?<!nothing )is assumed")
HYP_NAME = re.compile(r"(?:\[certified decision(?: in the function semantics| on the reading)? under "
                      r"|\bunder (?=the (?:named )?hypothes[ie]s ))"
                      r"(?:the named hypothesis |the hypothes[ie]s |the )?([^(:\]]*)")
NUMERIC = ("sample points", "checked numerically", "ueGuard")


def scope_lines(out):
    """The lines of the answer that the grade reads, without their indentation: the lines indented
    by exactly two spaces (top level) and the deeper lines under them (the parts of a sum, whose
    tags are indented by four spaces), except the deeper lines that follow a top-level line
    starting with `DISPLAY_OPENER` or `BRANCH_OPENER`. The head line `∫ … dx` is not indented and
    is not read."""
    res, skip = [], False
    for l in out.splitlines():
        if not l.startswith("  "):
            continue
        if not l.startswith("   "):
            t = l[2:]
            skip = t.startswith(DISPLAY_OPENER) or t.startswith(BRANCH_OPENER)
            res.append(t)
        elif not skip:
            res.append(l.strip())
    return res


def hyp_names(text):
    """The names of the hypotheses stated in `text` (for the reason `hyp:…`)."""
    names = []
    for m in HYP_NAME.finditer(text):
        seg = m.group(1)
        if seg.startswith("that the constant W"):
            found = ["W-nonzero"]
        elif seg.startswith("that mu"):
            found = ["mu-transcendental"]
        elif seg.startswith("transcendence of"):
            found = ["log-transcendental"]
        else:
            found = re.findall(r"\b[A-Z][A-Za-z0-9]+\b", seg)
        for n in found:
            if n not in names:
                names.append(n)
    return names


def branch_reason(out, v):
    """The lines `branch where …` of `Main.lean` (the input with the other value of a radical).
    `branch-differs`: the other branch has the other verdict (the top verdict `v` holds on one
    sign branch only); `branch-undecided`: it has none. `None`: no such line, or the same
    verdict on both branches."""
    res = None
    for l in out.splitlines():
        if not (l.startswith("  " + BRANCH_OPENER) and not l.startswith("   ")):
            continue
        t = l[2:]
        if ": there the integrand has no elementary antiderivative" in t:
            if v == "E":
                return "branch-differs"
        elif ": no decision for the input" in t or ": no answer within the time limit" in t:
            res = "branch-undecided"
        elif (", the input with the other value of the radical" in t
              or ", the input with the opposite sign of the radical" in t):   # before a255
            if v == "N":
                return "branch-differs"
        else:                       # a wording this script does not know: not counted as agreeing
            res = "branch-undecided"
    return res


def grade(out, v=None):
    """The grade of an answer whose verdict is `v` (`E` or `N`; by default the verdict read from
    `out`): `(letter, reasons)`, or `("-", [])` when there is no verdict. All tests are on the
    text of `scope_lines(out)`; the weakest grade that applies is the grade.

    U   no top-level line starts with `[certified`, `[after the change of variable` or
        `[unverified reading` (a259: the tool refuses such an answer; must be 0).
    D   the verdict is for a reading that the tool states and does not prove. One of:
        `unverified`  the words `unverified reading` occur (the tag `[unverified reading: …]`, or
                      `(the substituted integrand is the tool's unverified reading of the input…)`
                      after a tag);
        `cov`         a line starts with `[after the change of variable`;
        `numeric`     the words `sample points`, `checked numerically` or `ueGuard` occur (the
                      reading is linked to the input by floating-point samples);
        `node`        a line starts with `[node check failed`;
        `branch-differs`, `branch-undecided`   see `branch_reason`.
    C   not D, and the verdict is under a hypothesis that the answer states, or under the axiom:
        `schanuel`    the word `Schanuel` occurs (`axiom RTB.Schanuel.schanuel`, `schanuelBy`);
        `hyp:<names>` a tag starts `[certified decision under `, `[certified decision in the
                      function semantics under ` or `[certified decision on the reading under `,
                      or the words `under the hypothesis`, `under the hypotheses`, `under the
                      named hypothesis`, `a hypothesis of the theorem`, `is assumed` (not after
                      `nothing `) occur. (A hypothesis that the tool has discharged is worded
                      `… proved, not assumed`, which none of these match.)
    B   not C or D, verdict E, and no certified antiderivative (`has_anti`); reason `abandoned`
        when the line `(the search for a certified antiderivative was abandoned …)` is there (the
        grade then depends on the load of the machine).
    A   otherwise: a tag `[certified …]` with none of the marks above; for E, with a certified
        antiderivative.
    For E with grade C or D the reason `noanti` is added when there is no certified
    antiderivative; `reading` is added (any grade) when a top-level line starts with `read ` or
    `[read `: the answer goes through a reading whose status (proved or not) is told in prose
    only, see the proposal of a266 for the wording of the tool."""
    if v is None:
        v = verdict(out)
    if v not in ("E", "N"):
        return "-", []
    if not has_tag(out):
        return "U", []
    lines = scope_lines(out)
    text = "\n".join(lines)
    d, c, extra = [], [], []
    if "unverified reading" in text:
        d.append("unverified")
    if any(l.startswith("[after the change of variable") for l in lines):
        d.append("cov")
    if any(w in text for w in NUMERIC):
        d.append("numeric")
    if any(l.startswith("[node check failed") for l in lines):
        d.append("node")
    b = branch_reason(out, v)
    if b:
        d.append(b)
    if "Schanuel" in text:
        c.append("schanuel")
    if HYP_TAG.search(text) or HYP_TEXT.search(text):
        ns = hyp_names(text)
        c.append("hyp:" + ("+".join(ns) if ns else "unnamed"))
    anti = v == "N" or has_anti(out)
    if any(l.startswith("  read ") or l.startswith("  [read ") for l in out.splitlines()):
        extra.append("reading")
    if "(the search for a certified antiderivative was abandoned" in text:
        extra.append("abandoned")
    if d or c:
        return ("D" if d else "C"), d + c + ([] if anti else ["noanti"]) + extra
    return ("A" if anti else "B"), extra


GRADE_LINE = re.compile(r"^  \[grade: ([ABCD])(?: ([^\]\s]+))?\]\s*$")


def grade_line(out):
    """(a273) The grade line of the tool: the last line of the answer block indented by exactly
    two spaces, when it is `[grade: X]` or `[grade: X r1,r2,…]` (the timing line `[… ms]` of
    `--time` after it is skipped). `(letter, reasons)`, or `None` when the answer has no such
    line (an executable before a273, or an answer without a verdict)."""
    for l in reversed(out.splitlines()):
        if not l.startswith("  ") or l.startswith("   "):
            continue
        if re.match(r"^  \[\d+ ms\]$", l):
            continue
        m = GRADE_LINE.match(l)
        if not m:
            return None
        return m.group(1), (m.group(2).split(",") if m.group(2) else [])
    return None


def grade_token(g, reasons):
    """`A`, `B[abandoned]`, `C[schanuel,noanti]`, … (no space inside)."""
    return g + ("[" + ",".join(reasons) + "]" if reasons else "")


def parse_token(tok):
    """The inverse of `grade_token`: `(letter, set of reasons)`; `None` for `-` or no token."""
    if not tok or tok == "-":
        return None
    m = re.match(r"^([ABCDU])(?:\[(.*)\])?$", tok)
    if not m:
        return None
    return m.group(1), set(m.group(2).split(",")) if m.group(2) else set()


# ---------------------------------------------------------------------------------------------
# (a266) the comparison with an earlier run

STATUSES = ("ok", "WRONG", "SLOW", "outside", "NOANS", "REJECT", "CRASH", "STDERR")
LINE = re.compile(r"^(" + "|".join(STATUSES) + r")\s+(\S+)\s+(?:(\S+)\s+)?(\d+\.\d+)s  (.*)$")
FAILS = ("WRONG", "CRASH", "STDERR", "SLOW")


def read_run(path):
    """The vector lines of an earlier output of this script: a dictionary from (formula, k) — the
    k-th occurrence of the formula in the file, since a formula can be listed twice — to
    (status, label, grade token or None). Both line formats are read (with and without grade)."""
    res, seen = {}, {}
    with open(path, encoding="utf-8") as fh:
        for l in fh:
            m = LINE.match(l.rstrip("\n"))
            if not m:
                continue
            st, want, tok, _, f = m.groups()
            k = seen.get(f, 0)
            seen[f] = k + 1
            res[(f, k)] = (st, want, tok)
    return res


def compare(base, cur):
    """`base`, `cur`: dictionaries as returned by `read_run`. The list of the differences
    `(kind, text, formula)` with kind `regress`, `improve`, `differ`, `new`, `missing`, in the
    order of `cur` (the missing ones last), and the number of ok vectors of both runs whose grade
    could not be compared (no grade column in the earlier run)."""
    res, nograde = [], 0
    for key, (st, want, tok) in cur.items():
        f = key[0]
        if key not in base:
            res.append(("new", f"{st} {tok or '-'}", f))
            continue
        st0, want0, tok0 = base[key]
        if want0 != want:
            res.append(("regress", f"label {want0} -> {want} (status {st0} -> {st})", f))
            continue
        if st0 != st:
            if st0 == "ok":
                kind, what = "regress", "ok answer lost"
            elif st == "ok":
                kind, what = "improve", "now ok"
            elif st in FAILS:
                kind, what = "regress", "new " + st
            else:
                kind, what = "differ", "status"
            res.append((kind, f"{what}: {st0} -> {st}" + (f" {tok}" if st == "ok" else ""), f))
            continue
        if st != "ok":
            continue
        g0, g1 = parse_token(tok0), parse_token(tok)
        if g0 is None or g1 is None:
            nograde += 1
            continue
        if g0 == g1:
            continue
        if RANK[g1[0]] < RANK[g0[0]]:
            kind, what = "regress", "grade lowered"
        elif RANK[g1[0]] > RANK[g0[0]]:
            kind, what = "improve", "grade raised"
        elif "noanti" in g1[1] and "noanti" not in g0[1]:
            kind, what = "regress", "certified antiderivative lost"
        elif "noanti" in g0[1] and "noanti" not in g1[1]:
            kind, what = "improve", "certified antiderivative gained"
        else:
            kind, what = "differ", "reasons"
        res.append((kind, f"{what}: {tok0} -> {tok}", f))
    for key, (st0, want0, tok0) in base.items():
        if key not in cur:
            res.append(("missing", f"was {st0} {tok0 or '-'}", key[0]))
    return res, nograde


# ---------------------------------------------------------------------------------------------

MODES = ("--total", "--ref", "--nocert")
OPTIONS = ("--strict", "--old-lines")
FILE_OPTIONS = ("--compare", "--reasons", "--record")


def usage(msg):
    sys.stderr.write(f"bench.py: {msg}\n"
                     "usage: scripts/bench.py [seconds, default 20] [test file] "
                     "[--total | --ref | --nocert] [--strict] [--compare <file>] [--old-lines] "
                     "[--reasons <file>] [--record <file>]\n")
    sys.exit(2)


def parse_args(argv):
    """`(limit, test file or None, mode flags for rtb, strict, compare file or None, old lines,
    reasons file or None, record file or None)`."""
    flags, args, strict, cmp_path, old_lines = [], [], False, None, False
    extra = {"--reasons": None, "--record": None}
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in MODES:
            if a not in flags:
                flags.append(a)
        elif a == "--strict":
            strict = True
        elif a == "--old-lines":
            old_lines = True
        elif a == "--compare" or a.startswith("--compare="):
            if "=" in a:
                cmp_path = a.split("=", 1)[1]
            else:
                i += 1
                if i >= len(argv):
                    usage("--compare needs a file")
                cmp_path = argv[i]
            if not cmp_path:
                usage("--compare needs a file")
        elif a.split("=", 1)[0] in extra:
            k = a.split("=", 1)[0]
            if "=" in a:
                v = a.split("=", 1)[1]
            else:
                i += 1
                if i >= len(argv):
                    usage(f"{k} needs a file")
                v = argv[i]
            if not v:
                usage(f"{k} needs a file")
            extra[k] = v
        elif a.startswith("--"):
            usage(f"unknown flag {a} (flags: {', '.join(MODES + OPTIONS)}, --compare <file>, "
                  "--reasons <file>, --record <file>)")
        else:
            args.append(a)
        i += 1
    if len(flags) > 1:
        usage(f"at most one of {', '.join(MODES)} (given: {' '.join(flags)})")
    if len(args) > 2:
        usage(f"too many arguments: {' '.join(args[2:])}")
    lim = 20.0
    if args:
        try:
            lim = float(args[0])
        except ValueError:
            usage(f"the time limit is not a number: {args[0]}")
        if not lim > 0:
            usage(f"the time limit must be positive: {args[0]}")
    return (lim, (args[1] if len(args) > 1 else None), flags, strict, cmp_path, old_lines,
            extra["--reasons"], extra["--record"])


def read_vectors(path):
    """The vectors `(label, formula)` of the test file; a usage error for a line without `|` or
    with a label other than E, N."""
    vs = []
    with open(path, encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            if "|" not in line:
                usage(f"{path}:{n}: no `|` in the line")
            want, f = line.split("|", 1)
            want, f = want.strip(), f.strip()
            if want not in ("E", "N"):
                usage(f"{path}:{n}: the label is `{want}`, not E or N")
            if not f:
                usage(f"{path}:{n}: no formula")
            vs.append((want, f))
    return vs


def run_one(R, flags, f, lim):
    """`(stdout, stderr, return code or None after the time limit, seconds)`."""
    t0 = time.time()
    try:
        p = subprocess.run([R] + flags + [f], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           timeout=lim)
        out = p.stdout.decode("utf-8", "replace")
        err = p.stderr.decode("utf-8", "replace")
        rc = p.returncode
    except subprocess.TimeoutExpired:
        out, err, rc = "", "", None
    return out, err, rc, time.time() - t0


def main(argv):
    here = os.getcwd()
    lim, path, flags, strict, cmp_path, old_lines, reasons_path, record_path = parse_args(argv)

    def find(p):                    # a path as given from the caller's directory, else from the repo
        q = os.path.join(here, p)
        return q if os.path.exists(q) else p

    if path is not None:
        path = find(path)
    if cmp_path is not None:
        cmp_path = find(cmp_path)
    if reasons_path is not None:
        reasons_path = os.path.join(here, reasons_path)
    if record_path is not None:
        record_path = os.path.join(here, record_path)
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    if path is None:
        path = "tests/integrals.txt"
    total = bool(flags)
    # (a203) `RTB_BIN`: another executable (e.g. a copy kept while the tool is rebuilt)
    R = os.environ.get("RTB_BIN", ".lake/build/bin/rtb")
    if not os.path.isfile(path):
        usage(f"no test file {path}")
    if not (os.path.isfile(R) and os.access(R, os.X_OK)):
        usage(f"no executable {R} (set RTB_BIN)")
    base = None
    if cmp_path is not None:
        if not os.path.isfile(cmp_path):
            usage(f"no file {cmp_path} to compare with")
        base = read_run(cmp_path)
        if not base:
            usage(f"{cmp_path}: no vector line of an earlier run")
    vectors = read_vectors(path)

    ok = bad = slow = unk = full = eonly = chg = outside = 0
    untagged = []
    unvread = 0
    tsum = 0.0
    worst = (0.0, "")
    changed = []
    # (a266)
    nlab = {"E": 0, "N": 0}
    words = {"no answer": 0, "unsupported": 0, "parse error": 0, None: 0}
    crash_rc = crash_err = 0
    gcount = {"E": {g: 0 for g in GRADES}, "N": {g: 0 for g in GRADES}}
    rcount = {}
    cur, seen = {}, {}
    # (a273) the source of the grades, the full reasons of the answers of grade D
    from_line = from_prose = 0
    dreasons = {}
    rec = open(record_path, "w", encoding="utf-8") if record_path else None
    for want, f in vectors:
        nlab[want] += 1
        out, err, rc, dt = run_one(R, flags, f, lim)
        if rec is not None:
            import json
            rec.write(json.dumps({"want": want, "f": f, "out": out, "err": err, "rc": rc,
                                  "dt": round(dt, 3)}) + "\n")
            rec.flush()
        got = "TIMEOUT" if rc is None else None
        word = None
        if got is None:
            word, got = verdict_word(out)
            old = old_verdict(out)
            if old != got:
                changed.append((want, old, got, f, answer_line(out)))
        # the three counters of the harness before a266, computed as before (see the docstring)
        if "[certified" in out:
            if got == "N" or has_anti(out):
                full += 1
            else:
                eonly += 1
        elif "[after the change of variable" in out:
            chg += 1
        if got in ("E", "N"):
            if not has_tag(out):
                untagged.append((want, got, f))
            elif "[certified" not in out and "[after the change of variable" not in out:
                unvread += 1
        tok = "-"
        # (a273) status 2 with a parse error printed is the tool's refusal of the input
        parse_err = rc == 2 and word == "parse error"
        if rc is not None and rc != 0 and not parse_err:
            st = "CRASH"; crash_rc += 1
        elif rc == 0 and err.strip():
            st = "STDERR"; crash_err += 1
        elif got == want:
            st = "ok"; ok += 1; tsum += dt
            if dt > worst[0]: worst = (dt, f)
            gl = grade_line(out)
            if gl is not None:
                g, reasons = gl; from_line += 1
            else:
                g, reasons = grade(out, got); from_prose += 1
            tok = grade_token(g, reasons)
            gcount[want][g] += 1
            for r in reasons:
                if g == "D":
                    e = dreasons.setdefault(r, [0, 0, 0, f])
                    e[0] += 1; e[1 if want == "E" else 2] += 1
                r = r.split(":", 1)[0]
                rcount[r] = rcount.get(r, 0) + 1
        elif got == "TIMEOUT": st = "SLOW"; slow += 1
        elif got == "OUTSIDE": st = "outside"; outside += 1
        elif got in ("NOANS", "REJECT"):
            st = got; unk += 1
            words[word] += 1
        else: st = "WRONG"; bad += 1
        if old_lines:
            print(f"{st:8} {want:5} {dt:8.3f}s  {f}", flush=True)
        else:
            print(f"{st:8} {want:5} {tok:8} {dt:8.3f}s  {f}", flush=True)
        if st in ("CRASH", "STDERR"):
            e1 = err.strip().splitlines()[0][:200] if err.strip() else "(empty)"
            print(f"detail   return code {rc}; verdict read: {got}; stderr: {e1}", flush=True)
        k = seen.get(f, 0)
        seen[f] = k + 1
        cur[(f, k)] = (st, want, None if tok == "-" else tok)
    # (a203) the vectors whose class differs from the one of the harness before a203, listed before
    # the summary (whose three lines stay the last ones)
    for want, old, new, f, al in changed:
        print(f"changed  {want:5} old {old:7} -> {new:7} {f}   | {al}")
    print(f"classification changed against the harness before a203 (any line with the words): "
          f"{len(changed)}; of them counted correct before and not now: "
          f"{sum(1 for c in changed if c[1] == c[0])}, now and not before: "
          f"{sum(1 for c in changed if c[2] == c[0])}")
    # (a259) verdicts with no tag line, listed before the summary (whose three lines stay the last)
    for want, got, f in untagged:
        print(f"untagged {want:5} {got:5} {f}")
    print(f"verdicts without a theorem tag or a stated reading: {len(untagged)} (must be 0); "
          f"verdicts under a stated unverified reading alone: {unvread}")
    # (a266) the comparison with an earlier run, then the summary of a266; the three lines of
    # the harness before a266 stay the last
    regress = 0
    if base is not None:
        diffs, nograde = compare(base, cur)
        for kind, what, f in diffs:
            print(f"{kind:8} {what}  | {f}")
        cnt = {k: sum(1 for d in diffs if d[0] == k)
               for k in ("regress", "improve", "differ", "new", "missing")}
        regress = cnt["regress"] + cnt["missing"]
        print(f"compared with {cmp_path} ({len(base)} vectors): regressions {cnt['regress']}, "
              f"missing vectors {cnt['missing']}, improvements {cnt['improve']}, other "
              f"differences {cnt['differ']}, new vectors {cnt['new']}"
              + (f"; grades not compared (no grade in the earlier run): {nograde}"
                 if nograde else ""))
    n = len(vectors)
    crash = crash_rc + crash_err
    mode = flags[0] if flags else "default"
    print(f"vectors {n} (E {nlab['E']}, N {nlab['N']}); mode {mode}; limit {lim:g}s; "
          f"executable {R}")
    print(f"status: ok {ok}, wrong {bad}, timeout {slow}, no answer {words['no answer']}, "
          f"unsupported {words['unsupported']}, parse error {words['parse error']}, no verdict "
          f"line {words[None]}, outside the class {outside}, crash {crash} (return code not 0: "
          f"{crash_rc}; text on stderr with return code 0: {crash_err}); not ok {n - ok}")
    for lab in ("E", "N"):
        print(f"grades of the ok answers, {lab}: "
              + ", ".join(f"{g} {gcount[lab][g]}" for g in GRADES)
              + (" (N has no grade B)" if lab == "N" else ""))
    print("reasons among the ok answers (an answer can have several): "
          + (", ".join(f"{r} {rcount[r]}" for r in sorted(rcount)) if rcount else "none"))
    print(f"grades read from the grade line of the tool: {from_line}; from the prose rules of "
          f"this script (no grade line): {from_prose}")
    if rec is not None:
        rec.close()
    if reasons_path is not None:
        with open(reasons_path, "w", encoding="utf-8") as fh:
            fh.write("count\tE\tN\treason\texample\n")
            for r, e in sorted(dreasons.items(), key=lambda x: (-x[1][0], x[0])):
                fh.write(f"{e[0]}\t{e[1]}\t{e[2]}\t{r}\t{e[3]}\n")
    print(f"ok {ok}, wrong {bad}, timeout({lim:g}s) {slow}, no answer/rejected {unk}"
          + (f", outside the class {outside}" if total or outside else ""))
    print(f"complete certified answers: {full}; elementary certified without its antiderivative: "
          f"{eonly}; certified after a change of variable made by the tool: {chg}")
    print(f"total time of the correct answers {tsum:.1f}s, slowest {worst[0]:.2f}s ({worst[1]})")
    if bad or untagged or crash:
        return 1
    if strict and ok != n:
        return 3
    if regress:
        return 4
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
