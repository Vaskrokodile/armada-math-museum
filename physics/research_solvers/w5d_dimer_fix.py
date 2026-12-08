p = "/workspace/runs/wave5_supreme/physics_ready/w5d_dimer_cpp.cpp"
txt = open(p).read()
old = """    int r00 = a, r01 = b, r10 = c, r11 = d;
    while (r10 != 0) {
        if (abs(r00) < abs(r10)) { swap(r00, r10); swap(r01, r11); }
        int q = r00 / r10;
        r00 -= q * r10;
        r01 -= q * r11;
    }"""
new = """    int r00 = a, r01 = b, r10 = c, r11 = d;
    while (r10 != 0) {
        int q = r00 / r10;
        int t0 = r00 - q * r10, t1 = r01 - q * r11;
        r00 = r10; r01 = r11;
        r10 = t0;  r11 = t1;
    }"""
assert old in txt
txt = txt.replace(old, new)
# Also add 4x6? No, 24 bits is 16M array (64 MB) - totally fine on 1 TiB RAM!
# Let's test 4x4, Eis(3,2) M=19, 4x5 M=20, Eis(4,1) M=21, and twisted M=22, M=24!
old_main = """    eval_quotient("Eis(4,1) M=21", 4, 1, -1, 5);"""
new_main = """    eval_quotient("Eis(4,1) M=21", 4, 1, -1, 5);
    eval_quotient("Twisted M=22", 4, 2, -3, 4);
    eval_quotient("4x6 M=24", 4, 0, 0, 6);"""
assert old_main in txt
txt = txt.replace(old_main, new_main)
open(p, "w").write(txt)
