#!/usr/bin/env python3
"""Portable version of scripts/bench.sh (no GNU timeout / date needed):
   usage: scripts/bench.py [time limit per formula in seconds, default 20] [test file]
          [--total | --ref | --nocert]
Runs every vector of the test file through the `rtb` executable and reports the answer, whether
it is the expected one, the wall time, and the counts of certified answers. `--total`: the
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
computed: the vectors whose class changes are listed before the summary (`changed …`)."""
import subprocess, sys, time, os
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
flags = [a for a in sys.argv[1:] if a.startswith("--")]
args = [a for a in sys.argv[1:] if not a.startswith("--")]
total = bool(flags)
lim = float(args[0]) if args else 20.0
path = args[1] if len(args) > 1 else "tests/integrals.txt"
# (a203) `RTB_BIN`: another executable (e.g. a copy kept while the tool is rebuilt)
R = os.environ.get("RTB_BIN", ".lake/build/bin/rtb")

# the fixed words of the answer line, in the order they are tested ("not elementary" before
# "elementary"); each must end the line or be followed by a character that is not a letter
VERDICTS = (("not elementary", "N"), ("elementary", "E"), ("outside the class", "OUTSIDE"),
            ("no answer", "NOANS"), ("unsupported", "REJECT"), ("parse error", "REJECT"))


def verdict(out):
    """The class of the answer: the first line of the answer block (indented by exactly two
    spaces) that starts with one of the fixed words; REJECT when there is none."""
    for l in out.splitlines():
        if not l.startswith("  ") or l.startswith("   "):
            continue
        t = l[2:]
        for w, v in VERDICTS:
            if t.startswith(w) and (len(t) == len(w) or not t[len(w)].isalpha()):
                return v
    return "REJECT"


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


ok = bad = slow = unk = full = eonly = chg = outside = 0
untagged = []
unvread = 0
tsum = 0.0
worst = (0.0, "")
changed = []
for line in open(path, encoding="utf-8"):
    line = line.rstrip("\n")
    if not line or line.startswith("#"):
        continue
    want, f = line.split("|", 1)
    want, f = want.strip(), f.strip()
    t0 = time.time()
    try:
        out = subprocess.run([R] + flags + [f], capture_output=True,
                             text=True, timeout=lim).stdout
        got = None
    except subprocess.TimeoutExpired:
        out, got = "", "TIMEOUT"
    dt = time.time() - t0
    if got is None:
        got = verdict(out)
        old = old_verdict(out)
        if old != got:
            changed.append((want, old, got, f, answer_line(out)))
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
    if got == want:
        st = "ok"; ok += 1; tsum += dt
        if dt > worst[0]: worst = (dt, f)
    elif got == "TIMEOUT": st = "SLOW"; slow += 1
    elif got == "OUTSIDE": st = "outside"; outside += 1
    elif got in ("NOANS", "REJECT"): st = got; unk += 1
    else: st = "WRONG"; bad += 1
    print(f"{st:8} {want:5} {dt:8.3f}s  {f}", flush=True)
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
print(f"ok {ok}, wrong {bad}, timeout({lim:g}s) {slow}, no answer/rejected {unk}"
      + (f", outside the class {outside}" if total or outside else ""))
print(f"complete certified answers: {full}; elementary certified without its antiderivative: "
      f"{eonly}; certified after a change of variable made by the tool: {chg}")
print(f"total time of the correct answers {tsum:.1f}s, slowest {worst[0]:.2f}s ({worst[1]})")
sys.exit(1 if bad or untagged else 0)
