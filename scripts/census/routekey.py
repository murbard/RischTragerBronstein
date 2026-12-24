import re, json
def route(tags):
    """The route of an answer: the first `name_spec` of its first certificate tag (else the first
    function named 'the value of NAME', else the head of the tag)."""
    if not tags: return "(no tag)"
    t = tags[0]
    m = re.search(r"the value of ([A-Za-z0-9_.]+(?: [A-Za-z0-9_.]+)?)", t)
    m2 = re.search(r"([A-Za-z0-9_.]+)_spec", t)
    if m2 and (not m or m2.start() < m.start()): return m2.group(1)
    if m: return m.group(1)
    m = re.search(r"([A-Za-z0-9_.]+_(?:decides|correct|iff|sound|ok|valid)[A-Za-z0-9_]*)", t)
    if m: return m.group(1)
    return t[:70]
