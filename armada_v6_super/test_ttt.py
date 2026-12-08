import json
import urllib.request

payload = {
    "model": "spec_nt_25m",
    "prompt": "<PROBLEM> <NT> Find smallest odd prime p such that 2^p - 1 is composite. </PROBLEM>",
    "completion": "<WITNESS> PRIME=11; FACTOR=23; CHECK=(2**11-1)%23==0 </WITNESS>",
    "reward": 0.95,
    "zone": 0,
}
req = urllib.request.Request(
    "http://127.0.0.1:8000/v1/armada/ttt_update",
    data=json.dumps(payload).encode("utf-8"),
    headers={"Content-Type": "application/json"},
    method="POST",
)
with urllib.request.urlopen(req, timeout=120) as resp:
    print(resp.read().decode("utf-8"))
