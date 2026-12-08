import sys
sys.path.insert(0, "/workspace/runs/wave5_supreme/physics_ready")
from w5d_polycube_probe import test_window

W_r2_cube = sorted(set(
    [(x,y,z) for x in range(-2,3) for y in range(-2,3) for z in range(-2,3) if abs(x)+abs(y)+abs(z) <= 2] +
    [(x,y,z) for x in range(-1,2) for y in range(-1,2) for z in range(-1,2)]
))
W_r3 = sorted([(x,y,z) for x in range(-3,4) for y in range(-3,4) for z in range(-3,4) if abs(x)+abs(y)+abs(z) <= 3])

test_window("r2+cube33", W_r2_cube, two_level=False, max_states=5000)
test_window("r3_63", W_r3, two_level=False, max_states=15000)
