import time
import json
import urllib.request

payload = {
    "model": "spec_nt_25m",
    "prompt": "<PROBLEM> <NT> Find smallest prime p such that p mod 4 == 3 and 2^p - 1 is composite. </PROBLEM>",
    "n_branches": 256,
    "n_candidates": 256,
    "max_tokens": 32,
    "temperature": 0.7,
}
data = json.dumps(payload).encode("utf-8")
req = urllib.request.Request(
    "http://127.0.0.1:8000/v1/armada/fork_search",
    data=data,
    headers={"Content-Type": "application/json"},
    method="POST",
)
t0 = time.perf_counter()
with urllib.request.urlopen(req, timeout=180) as resp:
    body = json.loads(resp.read().decode("utf-8"))
dt = time.perf_counter() - t0
branches = body.get("branches", [])
total_toks = sum(len(b.get("token_ids", [])) if isinstance(b.get("token_ids"), list) else 32 for b in branches)
print(json.dumps({
    "n_branches_returned": len(branches),
    "elapsed_s": round(dt, 4),
    "total_tokens": total_toks,
    "tok_per_sec": round(total_toks / max(dt, 1e-6), 2),
    "sample_text": branches[0].get("text", "")[:120] if branches else "",
}, indent=2))
