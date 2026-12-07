import OMAReductions.R_oeis_a246810_R1

private def pChunk0 : List Nat :=
[
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229
]
private def pChunk1 : List Nat :=
[
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
  503, 509, 521, 523, 541
]
private def pChunk2 : List Nat :=
[
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
  739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863
]
private def pChunk3 : List Nat :=
[
  877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
  983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223
]
private def pChunk4 : List Nat :=
[
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
  1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
  1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553,
  1559, 1567, 1571, 1579, 1583
]
private def pChunk5 : List Nat :=
[
  1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
  1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
  1949, 1951, 1973, 1979, 1987
]
private def pChunk6 : List Nat :=
[
  1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
  2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
  2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
  2339, 2341, 2347, 2351, 2357
]
private def pChunk7 : List Nat :=
[
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
  2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
  2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711,
  2713, 2719, 2729, 2731, 2741
]
private def pChunk8 : List Nat :=
[
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
  2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999,
  3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
  3137, 3163, 3167, 3169, 3181
]
private def pChunk9 : List Nat :=
[
  3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
  3541, 3547, 3557, 3559, 3571
]
private def pChunk10 : List Nat :=
[
  3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
  3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
  3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 3967, 3989
]
private def pChunk11 : List Nat :=
[
  4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099,
  4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
  4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
  4363, 4373, 4391, 4397, 4409
]
private def pChunk12 : List Nat :=
[
  4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
  4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
  4799, 4801, 4813, 4817, 4831
]
private def pChunk13 : List Nat :=
[
  4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
  4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
  5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231,
  5233, 5237, 5261, 5273, 5279
]
private def pChunk14 : List Nat :=
[
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
  5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
  5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
  5659, 5669, 5683, 5689, 5693
]
private def pChunk15 : List Nat :=
[
  5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
  5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939,
  5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091,
  6101, 6113, 6121, 6131, 6133
]
private def pChunk16 : List Nat :=
[
  6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269,
  6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367,
  6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547,
  6551, 6553, 6563, 6569, 6571
]
private def pChunk17 : List Nat :=
[
  6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
  6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
  6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967,
  6971, 6977, 6983, 6991, 6997
]
private def pChunk18 : List Nat :=
[
  7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
  7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297,
  7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
  7477, 7481, 7487, 7489, 7499
]
private def pChunk19 : List Nat :=
[
  7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591,
  7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
  7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877,
  7879, 7883, 7901, 7907, 7919
]
private def pChunk20 : List Nat :=
[
  7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081,
  8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219,
  8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329,
  8353, 8363, 8369, 8377, 8387
]
private def pChunk21 : List Nat :=
[
  8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539,
  8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677,
  8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783,
  8803, 8807, 8819, 8821, 8831
]
private def pChunk22 : List Nat :=
[
  8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969,
  8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109,
  9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239,
  9241, 9257, 9277, 9281, 9283
]
private def pChunk23 : List Nat :=
[
  9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419,
  9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533,
  9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679,
  9689, 9697, 9719, 9721, 9733
]
private def pChunk24 : List Nat :=
[
  9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
  9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007,
  10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
  10151, 10159, 10163, 10169, 10177
]
private def pChunk25 : List Nat :=
[
  10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
  10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459,
  10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613,
  10627, 10631, 10639, 10651, 10657
]
private def pChunk26 : List Nat :=
[
  10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
  10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949,
  10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
  11113, 11117, 11119, 11131, 11149
]
private def pChunk27 : List Nat :=
[
  11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287,
  11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443,
  11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593,
  11597, 11617, 11621, 11633, 11657
]
private def pChunk28 : List Nat :=
[
  11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807,
  11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933,
  11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071,
  12073, 12097, 12101, 12107, 12109
]
private def pChunk29 : List Nat :=
[
  12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253,
  12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401,
  12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517,
  12527, 12539, 12541, 12547, 12553
]
private def pChunk30 : List Nat :=
[
  12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689,
  12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829,
  12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973,
  12979, 12983, 13001, 13003, 13007
]
private def pChunk31 : List Nat :=
[
  13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159,
  13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309,
  13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457,
  13463, 13469, 13477, 13487, 13499
]
private def pChunk32 : List Nat :=
[
  13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679,
  13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781,
  13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913,
  13921, 13931, 13933, 13963, 13967
]
private def pChunk33 : List Nat :=
[
  13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149,
  14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323,
  14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449,
  14461, 14479, 14489, 14503, 14519
]
private def pChunk34 : List Nat :=
[
  14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639,
  14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767,
  14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891,
  14897, 14923, 14929, 14939, 14947
]
private def pChunk35 : List Nat :=
[
  14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107,
  15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259,
  15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361,
  15373, 15377, 15383, 15391, 15401
]
private def pChunk36 : List Nat :=
[
  15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559,
  15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679,
  15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809,
  15817, 15823, 15859, 15877, 15881
]
private def pChunk37 : List Nat :=
[
  15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033,
  16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183,
  16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339,
  16349, 16361, 16363, 16369, 16381
]
private def pChunk38 : List Nat :=
[
  16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547,
  16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691,
  16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871,
  16879, 16883, 16889, 16901, 16903
]
private def pChunk39 : List Nat :=
[
  16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033,
  17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191,
  17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351,
  17359, 17377, 17383, 17387, 17389
]
private def pChunk40 : List Nat :=
[
  17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509,
  17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669,
  17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837,
  17839, 17851, 17863, 17881, 17891
]
private def pChunk41 : List Nat :=
[
  17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013,
  18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143,
  18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287,
  18289, 18301, 18307, 18311, 18313
]
private def pChunk42 : List Nat :=
[
  18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457,
  18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637,
  18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797,
  18803, 18839, 18859, 18869, 18899
]
private def pChunk43 : List Nat :=
[
  18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069,
  19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219,
  19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387,
  19391, 19403, 19417, 19421, 19423
]
private def pChunk44 : List Nat :=
[
  19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531,
  19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699,
  19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843,
  19853, 19861, 19867, 19889, 19891
]
private def pChunk45 : List Nat :=
[
  19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023,
  20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149,
  20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327,
  20333, 20341, 20347, 20353, 20357
]
private def pChunk46 : List Nat :=
[
  20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509,
  20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693,
  20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849,
  20857, 20873, 20879, 20887, 20897
]
private def pChunk47 : List Nat :=
[
  20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019,
  21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169,
  21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323,
  21341, 21347, 21377, 21379, 21383
]
private def pChunk48 : List Nat :=
[
  21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521,
  21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647,
  21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799,
  21803, 21817, 21821, 21839, 21841
]
private def pChunk49 : List Nat :=
[
  21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003,
  22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123,
  22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277,
  22279, 22283, 22291, 22303, 22307
]
private def pChunk50 : List Nat :=
[
  22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483,
  22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643,
  22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777,
  22783, 22787, 22807, 22811, 22817
]
private def pChunk51 : List Nat :=
[
  22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003,
  23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099,
  23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279,
  23291, 23293, 23297, 23311, 23321
]
private def pChunk52 : List Nat :=
[
  23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531,
  23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629,
  23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773,
  23789, 23801, 23813, 23819, 23827
]
private def pChunk53 : List Nat :=
[
  23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971,
  23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091,
  24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223,
  24229, 24239, 24247, 24251, 24281
]
private def pChunk54 : List Nat :=
[
  24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469,
  24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659,
  24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821,
  24841, 24847, 24851, 24859, 24877
]
private def pChunk55 : List Nat :=
[
  24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033,
  25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183,
  25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343,
  25349, 25357, 25367, 25373, 25391
]
private def pChunk56 : List Nat :=
[
  25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577,
  25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693,
  25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849,
  25867, 25873, 25889, 25903, 25913
]
private def pChunk57 : List Nat :=
[
  25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041,
  26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203,
  26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347,
  26357, 26371, 26387, 26393, 26399
]
private def pChunk58 : List Nat :=
[
  26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561,
  26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711,
  26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849,
  26861, 26863, 26879, 26881, 26891
]
private def pChunk59 : List Nat :=
[
  26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043,
  27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211,
  27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407,
  27409, 27427, 27431, 27437, 27449
]

private def primesChunks : List (List Nat) :=
  [pChunk0, pChunk1, pChunk2, pChunk3, pChunk4, pChunk5, pChunk6, pChunk7, pChunk8, pChunk9, pChunk10, pChunk11, pChunk12, pChunk13, pChunk14, pChunk15, pChunk16, pChunk17, pChunk18, pChunk19, pChunk20, pChunk21, pChunk22, pChunk23, pChunk24, pChunk25, pChunk26, pChunk27, pChunk28, pChunk29, pChunk30, pChunk31, pChunk32, pChunk33, pChunk34, pChunk35, pChunk36, pChunk37, pChunk38, pChunk39, pChunk40, pChunk41, pChunk42, pChunk43, pChunk44, pChunk45, pChunk46, pChunk47, pChunk48, pChunk49, pChunk50, pChunk51, pChunk52, pChunk53, pChunk54, pChunk55, pChunk56, pChunk57, pChunk58, pChunk59]

private def primesList : List Nat :=
  primesChunks.flatten ++ [27457]

private def noOddDivFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else (n % d != 0) && noOddDivFrom n fuel (d + 2)

private def isPrimeFast (n : Nat) : Bool :=
  if n == 2 then true
  else 2 < n && (n % 2 != 0) && noOddDivFrom n 82 3

private lemma noOddDivFrom_iff (n fuel d : Nat) (hd : d % 2 = 1) :
    noOddDivFrom n fuel d = true ↔
      ∀ m, d ≤ m → m < d + 2 * fuel → m * m ≤ n → m % 2 = 1 → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [noOddDivFrom, true_iff]
    intro m hm1 hm2
    omega
  | succ fuel ih =>
    simp only [noOddDivFrom]
    split_ifs with h1
    · simp only [true_iff]
      intro m hm1 _ hm3 _ _
      have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero, ih (d + 2) (by omega)]
      constructor
      · intro ⟨hnd, hrest⟩ m hm1 hm2 hm3 hm4 hm5
        rcases eq_or_lt_of_le hm1 with rfl | hlt
        · exact hnd hm5
        · exact hrest m (by omega) (by omega) hm3 hm4 hm5
      · intro h
        refine ⟨h d le_rfl (by omega) (by omega) hd, ?_⟩
        intro m hm1 hm2 hm3 hm4 hm5
        exact h m (by omega) (by omega) hm3 hm4 hm5

private lemma isPrimeFast_iff (n : Nat) (hn : n < 27458) :
    isPrimeFast n = true ↔ Nat.Prime n := by
  simp only [isPrimeFast]
  by_cases hn2 : n = 2
  · subst hn2
    simp [Nat.prime_two]
  · have hbeq : (n == 2) = false := beq_false_of_ne hn2
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero, noOddDivFrom_iff n 82 3 (by decide)]
    constructor
    · intro ⟨⟨h2, hodd⟩, hnd⟩
      by_contra hnp
      have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmsq : n.minFac * n.minFac ≤ n := by nlinarith
      have hlt167 : n.minFac < 167 := by nlinarith
      have hmin_ne2 : n.minFac ≠ 2 := by
        rintro heq
        apply hodd
        rw [← heq]
        exact Nat.minFac_dvd n
      have hmin_ge3 : 3 ≤ n.minFac := by
        have := hmin_prime.two_le
        omega
      have hmin_odd : n.minFac % 2 = 1 := by
        rcases hmin_prime.eq_two_or_odd with h2' | hodd'
        · exact absurd h2' hmin_ne2
        · exact hodd'
      exact hnd n.minFac hmin_ge3 (by omega) hmsq hmin_odd (Nat.minFac_dvd n)
    · intro hp
      have h2 : 2 < n := by
        have := hp.two_le
        omega
      have hnd2 : ¬ 2 ∣ n := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
      refine ⟨⟨h2, hnd2⟩, fun m hm1 _ hmsq _ hdvd => ?_⟩
      have hm_lt : m < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega

private def primesUpTo : List Nat :=
  (List.range 27458).filter isPrimeFast

private lemma rangeFilt_0 : (List.range' 0 230).filter isPrimeFast = pChunk0 := by decide
private lemma rangeFilt_1 : (List.range' 230 312).filter isPrimeFast = pChunk1 := by decide
private lemma rangeFilt_2 : (List.range' 542 322).filter isPrimeFast = pChunk2 := by decide
private lemma rangeFilt_3 : (List.range' 864 360).filter isPrimeFast = pChunk3 := by decide
private lemma rangeFilt_4 : (List.range' 1224 360).filter isPrimeFast = pChunk4 := by decide
private lemma rangeFilt_5 : (List.range' 1584 404).filter isPrimeFast = pChunk5 := by decide
private lemma rangeFilt_6 : (List.range' 1988 370).filter isPrimeFast = pChunk6 := by decide
private lemma rangeFilt_7 : (List.range' 2358 384).filter isPrimeFast = pChunk7 := by decide
private lemma rangeFilt_8 : (List.range' 2742 440).filter isPrimeFast = pChunk8 := by decide
private lemma rangeFilt_9 : (List.range' 3182 390).filter isPrimeFast = pChunk9 := by decide
private lemma rangeFilt_10 : (List.range' 3572 418).filter isPrimeFast = pChunk10 := by decide
private lemma rangeFilt_11 : (List.range' 3990 420).filter isPrimeFast = pChunk11 := by decide
private lemma rangeFilt_12 : (List.range' 4410 422).filter isPrimeFast = pChunk12 := by decide
private lemma rangeFilt_13 : (List.range' 4832 448).filter isPrimeFast = pChunk13 := by decide
private lemma rangeFilt_14 : (List.range' 5280 414).filter isPrimeFast = pChunk14 := by decide
private lemma rangeFilt_15 : (List.range' 5694 440).filter isPrimeFast = pChunk15 := by decide
private lemma rangeFilt_16 : (List.range' 6134 438).filter isPrimeFast = pChunk16 := by decide
private lemma rangeFilt_17 : (List.range' 6572 426).filter isPrimeFast = pChunk17 := by decide
private lemma rangeFilt_18 : (List.range' 6998 502).filter isPrimeFast = pChunk18 := by decide
private lemma rangeFilt_19 : (List.range' 7500 420).filter isPrimeFast = pChunk19 := by decide
private lemma rangeFilt_20 : (List.range' 7920 468).filter isPrimeFast = pChunk20 := by decide
private lemma rangeFilt_21 : (List.range' 8388 444).filter isPrimeFast = pChunk21 := by decide
private lemma rangeFilt_22 : (List.range' 8832 452).filter isPrimeFast = pChunk22 := by decide
private lemma rangeFilt_23 : (List.range' 9284 450).filter isPrimeFast = pChunk23 := by decide
private lemma rangeFilt_24 : (List.range' 9734 444).filter isPrimeFast = pChunk24 := by decide
private lemma rangeFilt_25 : (List.range' 10178 480).filter isPrimeFast = pChunk25 := by decide
private lemma rangeFilt_26 : (List.range' 10658 492).filter isPrimeFast = pChunk26 := by decide
private lemma rangeFilt_27 : (List.range' 11150 508).filter isPrimeFast = pChunk27 := by decide
private lemma rangeFilt_28 : (List.range' 11658 452).filter isPrimeFast = pChunk28 := by decide
private lemma rangeFilt_29 : (List.range' 12110 444).filter isPrimeFast = pChunk29 := by decide
private lemma rangeFilt_30 : (List.range' 12554 454).filter isPrimeFast = pChunk30 := by decide
private lemma rangeFilt_31 : (List.range' 13008 492).filter isPrimeFast = pChunk31 := by decide
private lemma rangeFilt_32 : (List.range' 13500 468).filter isPrimeFast = pChunk32 := by decide
private lemma rangeFilt_33 : (List.range' 13968 552).filter isPrimeFast = pChunk33 := by decide
private lemma rangeFilt_34 : (List.range' 14520 428).filter isPrimeFast = pChunk34 := by decide
private lemma rangeFilt_35 : (List.range' 14948 454).filter isPrimeFast = pChunk35 := by decide
private lemma rangeFilt_36 : (List.range' 15402 480).filter isPrimeFast = pChunk36 := by decide
private lemma rangeFilt_37 : (List.range' 15882 500).filter isPrimeFast = pChunk37 := by decide
private lemma rangeFilt_38 : (List.range' 16382 522).filter isPrimeFast = pChunk38 := by decide
private lemma rangeFilt_39 : (List.range' 16904 486).filter isPrimeFast = pChunk39 := by decide
private lemma rangeFilt_40 : (List.range' 17390 502).filter isPrimeFast = pChunk40 := by decide
private lemma rangeFilt_41 : (List.range' 17892 422).filter isPrimeFast = pChunk41 := by decide
private lemma rangeFilt_42 : (List.range' 18314 586).filter isPrimeFast = pChunk42 := by decide
private lemma rangeFilt_43 : (List.range' 18900 524).filter isPrimeFast = pChunk43 := by decide
private lemma rangeFilt_44 : (List.range' 19424 468).filter isPrimeFast = pChunk44 := by decide
private lemma rangeFilt_45 : (List.range' 19892 466).filter isPrimeFast = pChunk45 := by decide
private lemma rangeFilt_46 : (List.range' 20358 540).filter isPrimeFast = pChunk46 := by decide
private lemma rangeFilt_47 : (List.range' 20898 486).filter isPrimeFast = pChunk47 := by decide
private lemma rangeFilt_48 : (List.range' 21384 458).filter isPrimeFast = pChunk48 := by decide
private lemma rangeFilt_49 : (List.range' 21842 466).filter isPrimeFast = pChunk49 := by decide
private lemma rangeFilt_50 : (List.range' 22308 510).filter isPrimeFast = pChunk50 := by decide
private lemma rangeFilt_51 : (List.range' 22818 504).filter isPrimeFast = pChunk51 := by decide
private lemma rangeFilt_52 : (List.range' 23322 506).filter isPrimeFast = pChunk52 := by decide
private lemma rangeFilt_53 : (List.range' 23828 454).filter isPrimeFast = pChunk53 := by decide
private lemma rangeFilt_54 : (List.range' 24282 596).filter isPrimeFast = pChunk54 := by decide
private lemma rangeFilt_55 : (List.range' 24878 514).filter isPrimeFast = pChunk55 := by decide
private lemma rangeFilt_56 : (List.range' 25392 522).filter isPrimeFast = pChunk56 := by decide
private lemma rangeFilt_57 : (List.range' 25914 486).filter isPrimeFast = pChunk57 := by decide
private lemma rangeFilt_58 : (List.range' 26400 492).filter isPrimeFast = pChunk58 := by decide
private lemma rangeFilt_59 : (List.range' 26892 558).filter isPrimeFast = pChunk59 := by decide
private lemma rangeFilt_60 : (List.range' 27450 8).filter isPrimeFast = [27457] := by decide

private lemma primesList_len : primesList.length = 3001 := by
  have h1 : (primesChunks.map List.length).sum = 3000 := by decide
  simp [primesList, List.length_append, List.length_flatten, h1]

private lemma primesUpTo_eq : primesUpTo = primesList := by
  have hr : List.range 27458 =
      List.range' 0 230 ++ (List.range' 230 312 ++ (List.range' 542 322 ++ (List.range' 864 360 ++ (List.range' 1224 360 ++ (List.range' 1584 404 ++ (List.range' 1988 370 ++ (List.range' 2358 384 ++ (List.range' 2742 440 ++ (List.range' 3182 390 ++ (List.range' 3572 418 ++ (List.range' 3990 420 ++ (List.range' 4410 422 ++ (List.range' 4832 448 ++ (List.range' 5280 414 ++ (List.range' 5694 440 ++ (List.range' 6134 438 ++ (List.range' 6572 426 ++ (List.range' 6998 502 ++ (List.range' 7500 420 ++ (List.range' 7920 468 ++ (List.range' 8388 444 ++ (List.range' 8832 452 ++ (List.range' 9284 450 ++ (List.range' 9734 444 ++ (List.range' 10178 480 ++ (List.range' 10658 492 ++ (List.range' 11150 508 ++ (List.range' 11658 452 ++ (List.range' 12110 444 ++ (List.range' 12554 454 ++ (List.range' 13008 492 ++ (List.range' 13500 468 ++ (List.range' 13968 552 ++ (List.range' 14520 428 ++ (List.range' 14948 454 ++ (List.range' 15402 480 ++ (List.range' 15882 500 ++ (List.range' 16382 522 ++ (List.range' 16904 486 ++ (List.range' 17390 502 ++ (List.range' 17892 422 ++ (List.range' 18314 586 ++ (List.range' 18900 524 ++ (List.range' 19424 468 ++ (List.range' 19892 466 ++ (List.range' 20358 540 ++ (List.range' 20898 486 ++ (List.range' 21384 458 ++ (List.range' 21842 466 ++ (List.range' 22308 510 ++ (List.range' 22818 504 ++ (List.range' 23322 506 ++ (List.range' 23828 454 ++ (List.range' 24282 596 ++ (List.range' 24878 514 ++ (List.range' 25392 522 ++ (List.range' 25914 486 ++ (List.range' 26400 492 ++ (List.range' 26892 558 ++ (List.range' 27450 8)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
    rw [List.range_eq_range']
    rw [show (27458 : Nat) = 230 + 27228 from rfl, List.range'_append]
    rw [show (27228 : Nat) = 312 + 26916 from rfl, List.range'_append]
    rw [show (26916 : Nat) = 322 + 26594 from rfl, List.range'_append]
    rw [show (26594 : Nat) = 360 + 26234 from rfl, List.range'_append]
    rw [show (26234 : Nat) = 360 + 25874 from rfl, List.range'_append]
    rw [show (25874 : Nat) = 404 + 25470 from rfl, List.range'_append]
    rw [show (25470 : Nat) = 370 + 25100 from rfl, List.range'_append]
    rw [show (25100 : Nat) = 384 + 24716 from rfl, List.range'_append]
    rw [show (24716 : Nat) = 440 + 24276 from rfl, List.range'_append]
    rw [show (24276 : Nat) = 390 + 23886 from rfl, List.range'_append]
    rw [show (23886 : Nat) = 418 + 23468 from rfl, List.range'_append]
    rw [show (23468 : Nat) = 420 + 23048 from rfl, List.range'_append]
    rw [show (23048 : Nat) = 422 + 22626 from rfl, List.range'_append]
    rw [show (22626 : Nat) = 448 + 22178 from rfl, List.range'_append]
    rw [show (22178 : Nat) = 414 + 21764 from rfl, List.range'_append]
    rw [show (21764 : Nat) = 440 + 21324 from rfl, List.range'_append]
    rw [show (21324 : Nat) = 438 + 20886 from rfl, List.range'_append]
    rw [show (20886 : Nat) = 426 + 20460 from rfl, List.range'_append]
    rw [show (20460 : Nat) = 502 + 19958 from rfl, List.range'_append]
    rw [show (19958 : Nat) = 420 + 19538 from rfl, List.range'_append]
    rw [show (19538 : Nat) = 468 + 19070 from rfl, List.range'_append]
    rw [show (19070 : Nat) = 444 + 18626 from rfl, List.range'_append]
    rw [show (18626 : Nat) = 452 + 18174 from rfl, List.range'_append]
    rw [show (18174 : Nat) = 450 + 17724 from rfl, List.range'_append]
    rw [show (17724 : Nat) = 444 + 17280 from rfl, List.range'_append]
    rw [show (17280 : Nat) = 480 + 16800 from rfl, List.range'_append]
    rw [show (16800 : Nat) = 492 + 16308 from rfl, List.range'_append]
    rw [show (16308 : Nat) = 508 + 15800 from rfl, List.range'_append]
    rw [show (15800 : Nat) = 452 + 15348 from rfl, List.range'_append]
    rw [show (15348 : Nat) = 444 + 14904 from rfl, List.range'_append]
    rw [show (14904 : Nat) = 454 + 14450 from rfl, List.range'_append]
    rw [show (14450 : Nat) = 492 + 13958 from rfl, List.range'_append]
    rw [show (13958 : Nat) = 468 + 13490 from rfl, List.range'_append]
    rw [show (13490 : Nat) = 552 + 12938 from rfl, List.range'_append]
    rw [show (12938 : Nat) = 428 + 12510 from rfl, List.range'_append]
    rw [show (12510 : Nat) = 454 + 12056 from rfl, List.range'_append]
    rw [show (12056 : Nat) = 480 + 11576 from rfl, List.range'_append]
    rw [show (11576 : Nat) = 500 + 11076 from rfl, List.range'_append]
    rw [show (11076 : Nat) = 522 + 10554 from rfl, List.range'_append]
    rw [show (10554 : Nat) = 486 + 10068 from rfl, List.range'_append]
    rw [show (10068 : Nat) = 502 + 9566 from rfl, List.range'_append]
    rw [show (9566 : Nat) = 422 + 9144 from rfl, List.range'_append]
    rw [show (9144 : Nat) = 586 + 8558 from rfl, List.range'_append]
    rw [show (8558 : Nat) = 524 + 8034 from rfl, List.range'_append]
    rw [show (8034 : Nat) = 468 + 7566 from rfl, List.range'_append]
    rw [show (7566 : Nat) = 466 + 7100 from rfl, List.range'_append]
    rw [show (7100 : Nat) = 540 + 6560 from rfl, List.range'_append]
    rw [show (6560 : Nat) = 486 + 6074 from rfl, List.range'_append]
    rw [show (6074 : Nat) = 458 + 5616 from rfl, List.range'_append]
    rw [show (5616 : Nat) = 466 + 5150 from rfl, List.range'_append]
    rw [show (5150 : Nat) = 510 + 4640 from rfl, List.range'_append]
    rw [show (4640 : Nat) = 504 + 4136 from rfl, List.range'_append]
    rw [show (4136 : Nat) = 506 + 3630 from rfl, List.range'_append]
    rw [show (3630 : Nat) = 454 + 3176 from rfl, List.range'_append]
    rw [show (3176 : Nat) = 596 + 2580 from rfl, List.range'_append]
    rw [show (2580 : Nat) = 514 + 2066 from rfl, List.range'_append]
    rw [show (2066 : Nat) = 522 + 1544 from rfl, List.range'_append]
    rw [show (1544 : Nat) = 486 + 1058 from rfl, List.range'_append]
    rw [show (1058 : Nat) = 492 + 566 from rfl, List.range'_append]
    rw [show (566 : Nat) = 558 + 8 from rfl, List.range'_append]
  dsimp [primesUpTo, primesList, primesChunks]
  rw [hr]
  simp only [List.filter_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [rangeFilt_0, rangeFilt_1, rangeFilt_2, rangeFilt_3, rangeFilt_4, rangeFilt_5, rangeFilt_6, rangeFilt_7, rangeFilt_8, rangeFilt_9, rangeFilt_10, rangeFilt_11, rangeFilt_12, rangeFilt_13, rangeFilt_14, rangeFilt_15, rangeFilt_16, rangeFilt_17, rangeFilt_18, rangeFilt_19, rangeFilt_20, rangeFilt_21, rangeFilt_22, rangeFilt_23, rangeFilt_24, rangeFilt_25, rangeFilt_26, rangeFilt_27, rangeFilt_28, rangeFilt_29, rangeFilt_30, rangeFilt_31, rangeFilt_32, rangeFilt_33, rangeFilt_34, rangeFilt_35, rangeFilt_36, rangeFilt_37, rangeFilt_38, rangeFilt_39, rangeFilt_40, rangeFilt_41, rangeFilt_42, rangeFilt_43, rangeFilt_44, rangeFilt_45, rangeFilt_46, rangeFilt_47, rangeFilt_48, rangeFilt_49, rangeFilt_50, rangeFilt_51, rangeFilt_52, rangeFilt_53, rangeFilt_54, rangeFilt_55, rangeFilt_56, rangeFilt_57, rangeFilt_58, rangeFilt_59, rangeFilt_60]

private lemma primesList_pairwise : primesList.Pairwise (· < ·) := by
  rw [← primesUpTo_eq]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma primesList_nodup : primesList.Nodup :=
  primesList_pairwise.imp (fun h => ne_of_lt h)

private lemma filter_lt_length_of_pairwise {L : List Nat} (hpw : L.Pairwise (· < ·))
    (j : Nat) (hj : j < L.length) :
    (L.filter (· < L[j])).length = j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    rw [List.pairwise_cons] at hpw
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hnil : as.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        exact le_of_lt (hpw.1 x hx)
      simp [hnil]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      have hmem : as[j] ∈ as := List.getElem_mem hj
      have ha : a < as[j] := hpw.1 as[j] hmem
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true ha, ↓reduceIte,
        List.length_cons, Nat.add_right_cancel_iff]
      exact ih hpw.2 j hj

private lemma pr_eq_getD (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 3001) :
    OMA.S_oeis_a246810.pr i = primesList.getD (i - 1) 0 := by
  have hj : i - 1 < 3001 := by omega
  have hlen : i - 1 < primesList.length := by rw [primesList_len]; exact hj
  set q := primesList.getD (i - 1) 0
  have hq_elem : q = primesList[i - 1] := by
    simp [q, List.getD_eq_getElem?_getD, hlen]
  have hq_mem : q ∈ primesList := by
    rw [hq_elem]
    exact List.getElem_mem hlen
  have hq_filt : q ∈ primesUpTo := by
    rwa [primesUpTo_eq]
  simp only [primesUpTo, List.mem_filter, List.mem_range] at hq_filt
  obtain ⟨hq_lt, hq_fast⟩ := hq_filt
  have hq_prime : Nat.Prime q := (isPrimeFast_iff q hq_lt).mp hq_fast
  have hcount_lt : (primesList.filter (· < q)).length = i - 1 := by
    rw [hq_elem]
    exact filter_lt_length_of_pairwise primesList_pairwise (i - 1) hlen
  have hset_eq : (Finset.range q).filter Nat.Prime = primesList.toFinset.filter (· < q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · intro ⟨hr_lt, hr_prime⟩
      refine ⟨?_, hr_lt⟩
      rw [← primesUpTo_eq]
      simp only [primesUpTo, List.mem_filter, List.mem_range]
      exact ⟨by omega, (isPrimeFast_iff r (by omega)).mpr hr_prime⟩
    · intro ⟨hr_mem, hr_lt⟩
      refine ⟨hr_lt, ?_⟩
      rw [← primesUpTo_eq] at hr_mem
      simp only [primesUpTo, List.mem_filter, List.mem_range] at hr_mem
      exact (isPrimeFast_iff r hr_mem.1).mp hr_mem.2
  have hcard : Nat.count Nat.Prime q = i - 1 := by
    rw [Nat.count_eq_card_filter_range, hset_eq]
    have hnodup_filt : (primesList.filter (· < q)).Nodup := primesList_nodup.filter _
    have htofin : primesList.toFinset.filter (· < q) = (primesList.filter (· < q)).toFinset := by
      ext r
      simp
    rw [htofin, List.toFinset_card_of_nodup hnodup_filt, hcount_lt]
  dsimp [OMA.S_oeis_a246810.pr]
  rw [← hcard]
  exact Nat.nth_count hq_prime

private def threshList : List (Nat × Nat) :=
  [(20, 22027), (19, 13360), (18, 8104), (17, 4915), (16, 2981), (15, 1809), (14, 1097), (13, 666), (12, 404), (11, 245), (10, 149), (9, 91), (8, 55), (7, 34), (6, 21), (5, 13), (4, 8), (3, 5), (2, 3), (1, 2)]

private lemma threshList_valid :
    threshList.all (fun kt => (27182818286 : Nat) ^ kt.1 < (10000000000 : Nat) ^ kt.1 * kt.2 ^ 2 && 0 < kt.2) = true := by
  decide

private lemma log_gt_half_of_pow_lt (k t : Nat) (ht : 0 < t)
    (hpow : (27182818286 : Nat) ^ k < (10000000000 : Nat) ^ k * t ^ 2) :
    (k : Real) / 2 < Real.log (t : Real) := by
  have hpowR : ((27182818286 : Real) ^ k) < (10000000000 : Real) ^ k * (t : Real) ^ 2 := by
    exact_mod_cast hpow
  have h10pos : (0 : Real) < (10000000000 : Real) ^ k := by positivity
  have hfrac : ((27182818286 : Real) / 10000000000) ^ k < (t : Real) ^ 2 := by
    rw [div_pow, div_lt_iff₀ h10pos]
    linarith
  have hexp1 : Real.exp 1 < (27182818286 : Real) / 10000000000 := by
    linarith [Real.exp_one_lt_d9]
  have hexpk : (Real.exp 1) ^ k ≤ ((27182818286 : Real) / 10000000000) ^ k :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt hexp1) k
  have hexp_sq : (Real.exp ((k : Real) / 2)) ^ 2 = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hlt_sq : (Real.exp ((k : Real) / 2)) ^ 2 < (t : Real) ^ 2 := by
    linarith
  have ht_nonneg : (0 : Real) ≤ (t : Real) := by positivity
  have hexp_lt : Real.exp ((k : Real) / 2) < (t : Real) :=
    lt_of_pow_lt_pow_left₀ 2 ht_nonneg hlt_sq
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt
  rwa [Real.log_exp] at hlog

private lemma log_gt_half_mem (k t : Nat) (hmem : (k, t) ∈ threshList) :
    (k : Real) / 2 < Real.log (t : Real) := by
  have hall := List.all_eq_true.mp threshList_valid (k, t) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact log_gt_half_of_pow_lt k t hall.2 hall.1

private lemma firoozbakht_of_thresh (n a b k t : Nat) (hn : 1 ≤ n) (ha : 2 ≤ a) (hab : a < b)
    (ht : t ≤ a) (hgap : 2 * n * (b - a) < k * a) (hlogt : (k : Real) / 2 < Real.log (t : Real)) :
    (b : Real) < (a : Real) ^ (1 + 1 / (n : Real)) := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hn0 : 0 < n := by omega
  have haR : (0 : Real) < (a : Real) := by positivity
  have hbR : (0 : Real) < (b : Real) := by positivity
  have hnR : (0 : Real) < (n : Real) := by positivity
  have htR : (0 : Real) < (t : Real) := by
    by_contra hle
    have ht0 : t = 0 := by
      have : ¬ (0 : Real) < (t : Real) := hle
      exact Nat.eq_zero_of_not_pos (fun hpos => this (by positivity))
    subst ht0
    simp at hlogt
    have hk : (0 : Real) ≤ (k : Real) / 2 := by positivity
    linarith
  have hloga : (k : Real) / 2 < Real.log (a : Real) := by
    have hle : Real.log (t : Real) ≤ Real.log (a : Real) :=
      Real.log_le_log htR (by exact_mod_cast ht)
    linarith
  have hgapR : (2 : Real) * (n : Real) * ((b - a : Nat) : Real) < (k : Real) * (a : Real) := by
    exact_mod_cast hgap
  have hba : ((b - a : Nat) : Real) = (b : Real) - (a : Real) := by
    rw [Nat.cast_sub (le_of_lt hab)]
  rw [hba] at hgapR
  have hprod : (n : Real) * ((b : Real) - (a : Real)) < (a : Real) * Real.log (a : Real) := by
    nlinarith
  have hdiv : ((b : Real) - (a : Real)) / (a : Real) < Real.log (a : Real) / (n : Real) := by
    rw [div_lt_div_iff₀ haR hnR]
    linarith
  have hlog_div : Real.log ((b : Real) / (a : Real)) ≤ (b : Real) / (a : Real) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hbR haR)
  have hsub1 : (b : Real) / (a : Real) - 1 = ((b : Real) - (a : Real)) / (a : Real) := by
    field_simp
  have hlog_lt : Real.log (b : Real) - Real.log (a : Real) < Real.log (a : Real) / (n : Real) := by
    rw [← Real.log_div (ne_of_gt hbR) (ne_of_gt haR)]
    linarith
  have hlog_final : Real.log (b : Real) < Real.log (a : Real) * (1 + 1 / (n : Real)) := by
    have : Real.log (a : Real) * (1 + 1 / (n : Real)) = Real.log (a : Real) + Real.log (a : Real) / (n : Real) := by
      ring
    linarith
  rw [Real.rpow_def_of_pos haR, ← Real.exp_log hbR]
  exact Real.exp_lt_exp.mpr hlog_final

private lemma firoozbakht_of_pow (n a b : Nat) (hn : 1 ≤ n)
    (hpow : b ^ n < a ^ (n + 1)) :
    (b : Real) < (a : Real) ^ (1 + 1 / (n : Real)) := by
  have hpowR : (b : Real) ^ n < (a : Real) ^ (n + 1) := by exact_mod_cast hpow
  have ha0 : (0 : Real) ≤ (a : Real) := by positivity
  have hn0 : (n : Real) ≠ 0 := by positivity
  have hpow_eq : ((a : Real) ^ (1 + 1 / (n : Real))) ^ n = (a : Real) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
    have hexp : (1 + 1 / (n : Real)) * (n : Real) = ((n + 1 : Nat) : Real) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  rw [← hpow_eq] at hpowR
  exact lt_of_pow_lt_pow_left₀ n (by positivity) hpowR

private def checkStep (n a b : Nat) : Bool :=
  (2 ≤ a) && (a < b) &&
    ((threshList.any (fun kt => (kt.2 ≤ a) && (2 * n * (b - a) < kt.1 * a))) ||
     (b ^ n < a ^ (n + 1)))

private lemma checkStep_lt (n a b : Nat) (h : checkStep n a b = true) : a < b := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private lemma checkStep_sound (n a b : Nat) (hn : 1 ≤ n) (h : checkStep n a b = true) :
    (b : Real) < (a : Real) ^ (1 + 1 / (n : Real)) := by
  simp only [checkStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ⟨⟨ha, hab⟩, hmain⟩
  rcases hmain with ⟨⟨k, t⟩, hmem, ht, hgap⟩ | hpow
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht hgap
    exact firoozbakht_of_thresh n a b k t hn ha hab ht hgap (log_gt_half_mem k t hmem)
  · exact firoozbakht_of_pow n a b hn hpow

private def checkPairs : Nat → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | n, a :: b :: rest => checkStep n a b && checkPairs (n + 1) (b :: rest)

private lemma checkPairs_sound (start : Nat) (L : List Nat)
    (h : checkPairs start L = true) (idx : Nat) (hidx : idx + 1 < L.length) :
    checkStep (start + idx) (L.getD idx 0) (L.getD (idx + 1) 0) = true := by
  induction L generalizing start idx with
  | nil => simp at hidx
  | cons a rest ih =>
    cases rest with
    | nil => simp at hidx
    | cons b rest' =>
      simp only [checkPairs, Bool.and_eq_true] at h
      cases idx with
      | zero => simpa using h.1
      | succ idx =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
        simp only [List.getD_cons_succ]
        have := ih (start + 1) h.2 idx (Nat.succ_lt_succ hidx)
        rwa [show start + 1 + idx = start + (idx + 1) by omega] at this

private lemma checkPairs_cons_append (start a : Nat) (xs ys : List Nat)
    (h1 : checkPairs start (a :: xs) = true)
    (h2 : checkPairs (start + xs.length) ((a :: xs).getLast (List.cons_ne_nil a xs) :: ys) = true) :
    checkPairs start (a :: (xs ++ ys)) = true := by
  induction xs generalizing start a with
  | nil => simpa using h2
  | cons b xs ih =>
    simp only [List.cons_append, checkPairs, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have := ih (start + 1) b h1.2
    simp only [List.length_cons] at h2
    have hlast : (a :: b :: xs).getLast (List.cons_ne_nil a (b :: xs)) =
        (b :: xs).getLast (List.cons_ne_nil b xs) := rfl
    rw [hlast, show start + (xs.length + 1) = start + 1 + xs.length by omega] at h2
    exact this h2

private lemma checkPairs_append_bridge (start : Nat) (c ys : List Nat) (hc : c ≠ []) (hy : ys ≠ [])
    (h1 : checkPairs start c = true)
    (h2 : checkStep (start + c.length - 1) (c.getLast hc) (ys.head hy) = true)
    (h3 : checkPairs (start + c.length) ys = true) :
    checkPairs start (c ++ ys) = true := by
  cases c with
  | nil => exact absurd rfl hc
  | cons a xs =>
    cases ys with
    | nil => exact absurd rfl hy
    | cons y0 ys' =>
      apply checkPairs_cons_append start a xs (y0 :: ys') h1
      simp only [List.length_cons] at h2 h3 ⊢
      simp only [checkPairs, Bool.and_eq_true]
      exact ⟨h2, h3⟩

private lemma head_append_left {α : Type} (a b : List α) (ha : a ≠ []) (hab : a ++ b ≠ []) :
    (a ++ b).head hab = a.head ha := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x xs => rfl

private lemma chk_p0 : checkPairs 1 pChunk0 = true := by decide
private lemma chk_p1 : checkPairs 51 pChunk1 = true := by decide
private lemma chk_p2 : checkPairs 101 pChunk2 = true := by decide
private lemma chk_p3 : checkPairs 151 pChunk3 = true := by decide
private lemma chk_p4 : checkPairs 201 pChunk4 = true := by decide
private lemma chk_p5 : checkPairs 251 pChunk5 = true := by decide
private lemma chk_p6 : checkPairs 301 pChunk6 = true := by decide
private lemma chk_p7 : checkPairs 351 pChunk7 = true := by decide
private lemma chk_p8 : checkPairs 401 pChunk8 = true := by decide
private lemma chk_p9 : checkPairs 451 pChunk9 = true := by decide
private lemma chk_p10 : checkPairs 501 pChunk10 = true := by decide
private lemma chk_p11 : checkPairs 551 pChunk11 = true := by decide
private lemma chk_p12 : checkPairs 601 pChunk12 = true := by decide
private lemma chk_p13 : checkPairs 651 pChunk13 = true := by decide
private lemma chk_p14 : checkPairs 701 pChunk14 = true := by decide
private lemma chk_p15 : checkPairs 751 pChunk15 = true := by decide
private lemma chk_p16 : checkPairs 801 pChunk16 = true := by decide
private lemma chk_p17 : checkPairs 851 pChunk17 = true := by decide
private lemma chk_p18 : checkPairs 901 pChunk18 = true := by decide
private lemma chk_p19 : checkPairs 951 pChunk19 = true := by decide
private lemma chk_p20 : checkPairs 1001 pChunk20 = true := by decide
private lemma chk_p21 : checkPairs 1051 pChunk21 = true := by decide
private lemma chk_p22 : checkPairs 1101 pChunk22 = true := by decide
private lemma chk_p23 : checkPairs 1151 pChunk23 = true := by decide
private lemma chk_p24 : checkPairs 1201 pChunk24 = true := by decide
private lemma chk_p25 : checkPairs 1251 pChunk25 = true := by decide
private lemma chk_p26 : checkPairs 1301 pChunk26 = true := by decide
private lemma chk_p27 : checkPairs 1351 pChunk27 = true := by decide
private lemma chk_p28 : checkPairs 1401 pChunk28 = true := by decide
private lemma chk_p29 : checkPairs 1451 pChunk29 = true := by decide
private lemma chk_p30 : checkPairs 1501 pChunk30 = true := by decide
private lemma chk_p31 : checkPairs 1551 pChunk31 = true := by decide
private lemma chk_p32 : checkPairs 1601 pChunk32 = true := by decide
private lemma chk_p33 : checkPairs 1651 pChunk33 = true := by decide
private lemma chk_p34 : checkPairs 1701 pChunk34 = true := by decide
private lemma chk_p35 : checkPairs 1751 pChunk35 = true := by decide
private lemma chk_p36 : checkPairs 1801 pChunk36 = true := by decide
private lemma chk_p37 : checkPairs 1851 pChunk37 = true := by decide
private lemma chk_p38 : checkPairs 1901 pChunk38 = true := by decide
private lemma chk_p39 : checkPairs 1951 pChunk39 = true := by decide
private lemma chk_p40 : checkPairs 2001 pChunk40 = true := by decide
private lemma chk_p41 : checkPairs 2051 pChunk41 = true := by decide
private lemma chk_p42 : checkPairs 2101 pChunk42 = true := by decide
private lemma chk_p43 : checkPairs 2151 pChunk43 = true := by decide
private lemma chk_p44 : checkPairs 2201 pChunk44 = true := by decide
private lemma chk_p45 : checkPairs 2251 pChunk45 = true := by decide
private lemma chk_p46 : checkPairs 2301 pChunk46 = true := by decide
private lemma chk_p47 : checkPairs 2351 pChunk47 = true := by decide
private lemma chk_p48 : checkPairs 2401 pChunk48 = true := by decide
private lemma chk_p49 : checkPairs 2451 pChunk49 = true := by decide
private lemma chk_p50 : checkPairs 2501 pChunk50 = true := by decide
private lemma chk_p51 : checkPairs 2551 pChunk51 = true := by decide
private lemma chk_p52 : checkPairs 2601 pChunk52 = true := by decide
private lemma chk_p53 : checkPairs 2651 pChunk53 = true := by decide
private lemma chk_p54 : checkPairs 2701 pChunk54 = true := by decide
private lemma chk_p55 : checkPairs 2751 pChunk55 = true := by decide
private lemma chk_p56 : checkPairs 2801 pChunk56 = true := by decide
private lemma chk_p57 : checkPairs 2851 pChunk57 = true := by decide
private lemma chk_p58 : checkPairs 2901 pChunk58 = true := by decide
private lemma chk_p59 : checkPairs 2951 pChunk59 = true := by decide
private lemma chk_b0 : checkStep 50 229 233 = true := by decide
private lemma chk_b1 : checkStep 100 541 547 = true := by decide
private lemma chk_b2 : checkStep 150 863 877 = true := by decide
private lemma chk_b3 : checkStep 200 1223 1229 = true := by decide
private lemma chk_b4 : checkStep 250 1583 1597 = true := by decide
private lemma chk_b5 : checkStep 300 1987 1993 = true := by decide
private lemma chk_b6 : checkStep 350 2357 2371 = true := by decide
private lemma chk_b7 : checkStep 400 2741 2749 = true := by decide
private lemma chk_b8 : checkStep 450 3181 3187 = true := by decide
private lemma chk_b9 : checkStep 500 3571 3581 = true := by decide
private lemma chk_b10 : checkStep 550 3989 4001 = true := by decide
private lemma chk_b11 : checkStep 600 4409 4421 = true := by decide
private lemma chk_b12 : checkStep 650 4831 4861 = true := by decide
private lemma chk_b13 : checkStep 700 5279 5281 = true := by decide
private lemma chk_b14 : checkStep 750 5693 5701 = true := by decide
private lemma chk_b15 : checkStep 800 6133 6143 = true := by decide
private lemma chk_b16 : checkStep 850 6571 6577 = true := by decide
private lemma chk_b17 : checkStep 900 6997 7001 = true := by decide
private lemma chk_b18 : checkStep 950 7499 7507 = true := by decide
private lemma chk_b19 : checkStep 1000 7919 7927 = true := by decide
private lemma chk_b20 : checkStep 1050 8387 8389 = true := by decide
private lemma chk_b21 : checkStep 1100 8831 8837 = true := by decide
private lemma chk_b22 : checkStep 1150 9283 9293 = true := by decide
private lemma chk_b23 : checkStep 1200 9733 9739 = true := by decide
private lemma chk_b24 : checkStep 1250 10177 10181 = true := by decide
private lemma chk_b25 : checkStep 1300 10657 10663 = true := by decide
private lemma chk_b26 : checkStep 1350 11149 11159 = true := by decide
private lemma chk_b27 : checkStep 1400 11657 11677 = true := by decide
private lemma chk_b28 : checkStep 1450 12109 12113 = true := by decide
private lemma chk_b29 : checkStep 1500 12553 12569 = true := by decide
private lemma chk_b30 : checkStep 1550 13007 13009 = true := by decide
private lemma chk_b31 : checkStep 1600 13499 13513 = true := by decide
private lemma chk_b32 : checkStep 1650 13967 13997 = true := by decide
private lemma chk_b33 : checkStep 1700 14519 14533 = true := by decide
private lemma chk_b34 : checkStep 1750 14947 14951 = true := by decide
private lemma chk_b35 : checkStep 1800 15401 15413 = true := by decide
private lemma chk_b36 : checkStep 1850 15881 15887 = true := by decide
private lemma chk_b37 : checkStep 1900 16381 16411 = true := by decide
private lemma chk_b38 : checkStep 1950 16903 16921 = true := by decide
private lemma chk_b39 : checkStep 2000 17389 17393 = true := by decide
private lemma chk_b40 : checkStep 2050 17891 17903 = true := by decide
private lemma chk_b41 : checkStep 2100 18313 18329 = true := by decide
private lemma chk_b42 : checkStep 2150 18899 18911 = true := by decide
private lemma chk_b43 : checkStep 2200 19423 19427 = true := by decide
private lemma chk_b44 : checkStep 2250 19891 19913 = true := by decide
private lemma chk_b45 : checkStep 2300 20357 20359 = true := by decide
private lemma chk_b46 : checkStep 2350 20897 20899 = true := by decide
private lemma chk_b47 : checkStep 2400 21383 21391 = true := by decide
private lemma chk_b48 : checkStep 2450 21841 21851 = true := by decide
private lemma chk_b49 : checkStep 2500 22307 22343 = true := by decide
private lemma chk_b50 : checkStep 2550 22817 22853 = true := by decide
private lemma chk_b51 : checkStep 2600 23321 23327 = true := by decide
private lemma chk_b52 : checkStep 2650 23827 23831 = true := by decide
private lemma chk_b53 : checkStep 2700 24281 24317 = true := by decide
private lemma chk_b54 : checkStep 2750 24877 24889 = true := by decide
private lemma chk_b55 : checkStep 2800 25391 25409 = true := by decide
private lemma chk_b56 : checkStep 2850 25913 25919 = true := by decide
private lemma chk_b57 : checkStep 2900 26399 26407 = true := by decide
private lemma chk_b58 : checkStep 2950 26891 26893 = true := by decide
private lemma chk_b59 : checkStep 3000 27449 27457 = true := by decide

private lemma checkPairs_all : checkPairs 1 primesList = true := by
  dsimp [primesList, primesChunks]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  refine checkPairs_append_bridge 1 pChunk0 _ (by decide) (by simp) chk_p0 ?_ ?_
  · rw [head_append_left pChunk1 _ (by decide)]; exact chk_b0
  rw [show 1 + pChunk0.length = 51 from rfl]
  refine checkPairs_append_bridge 51 pChunk1 _ (by decide) (by simp) chk_p1 ?_ ?_
  · rw [head_append_left pChunk2 _ (by decide)]; exact chk_b1
  rw [show 51 + pChunk1.length = 101 from rfl]
  refine checkPairs_append_bridge 101 pChunk2 _ (by decide) (by simp) chk_p2 ?_ ?_
  · rw [head_append_left pChunk3 _ (by decide)]; exact chk_b2
  rw [show 101 + pChunk2.length = 151 from rfl]
  refine checkPairs_append_bridge 151 pChunk3 _ (by decide) (by simp) chk_p3 ?_ ?_
  · rw [head_append_left pChunk4 _ (by decide)]; exact chk_b3
  rw [show 151 + pChunk3.length = 201 from rfl]
  refine checkPairs_append_bridge 201 pChunk4 _ (by decide) (by simp) chk_p4 ?_ ?_
  · rw [head_append_left pChunk5 _ (by decide)]; exact chk_b4
  rw [show 201 + pChunk4.length = 251 from rfl]
  refine checkPairs_append_bridge 251 pChunk5 _ (by decide) (by simp) chk_p5 ?_ ?_
  · rw [head_append_left pChunk6 _ (by decide)]; exact chk_b5
  rw [show 251 + pChunk5.length = 301 from rfl]
  refine checkPairs_append_bridge 301 pChunk6 _ (by decide) (by simp) chk_p6 ?_ ?_
  · rw [head_append_left pChunk7 _ (by decide)]; exact chk_b6
  rw [show 301 + pChunk6.length = 351 from rfl]
  refine checkPairs_append_bridge 351 pChunk7 _ (by decide) (by simp) chk_p7 ?_ ?_
  · rw [head_append_left pChunk8 _ (by decide)]; exact chk_b7
  rw [show 351 + pChunk7.length = 401 from rfl]
  refine checkPairs_append_bridge 401 pChunk8 _ (by decide) (by simp) chk_p8 ?_ ?_
  · rw [head_append_left pChunk9 _ (by decide)]; exact chk_b8
  rw [show 401 + pChunk8.length = 451 from rfl]
  refine checkPairs_append_bridge 451 pChunk9 _ (by decide) (by simp) chk_p9 ?_ ?_
  · rw [head_append_left pChunk10 _ (by decide)]; exact chk_b9
  rw [show 451 + pChunk9.length = 501 from rfl]
  refine checkPairs_append_bridge 501 pChunk10 _ (by decide) (by simp) chk_p10 ?_ ?_
  · rw [head_append_left pChunk11 _ (by decide)]; exact chk_b10
  rw [show 501 + pChunk10.length = 551 from rfl]
  refine checkPairs_append_bridge 551 pChunk11 _ (by decide) (by simp) chk_p11 ?_ ?_
  · rw [head_append_left pChunk12 _ (by decide)]; exact chk_b11
  rw [show 551 + pChunk11.length = 601 from rfl]
  refine checkPairs_append_bridge 601 pChunk12 _ (by decide) (by simp) chk_p12 ?_ ?_
  · rw [head_append_left pChunk13 _ (by decide)]; exact chk_b12
  rw [show 601 + pChunk12.length = 651 from rfl]
  refine checkPairs_append_bridge 651 pChunk13 _ (by decide) (by simp) chk_p13 ?_ ?_
  · rw [head_append_left pChunk14 _ (by decide)]; exact chk_b13
  rw [show 651 + pChunk13.length = 701 from rfl]
  refine checkPairs_append_bridge 701 pChunk14 _ (by decide) (by simp) chk_p14 ?_ ?_
  · rw [head_append_left pChunk15 _ (by decide)]; exact chk_b14
  rw [show 701 + pChunk14.length = 751 from rfl]
  refine checkPairs_append_bridge 751 pChunk15 _ (by decide) (by simp) chk_p15 ?_ ?_
  · rw [head_append_left pChunk16 _ (by decide)]; exact chk_b15
  rw [show 751 + pChunk15.length = 801 from rfl]
  refine checkPairs_append_bridge 801 pChunk16 _ (by decide) (by simp) chk_p16 ?_ ?_
  · rw [head_append_left pChunk17 _ (by decide)]; exact chk_b16
  rw [show 801 + pChunk16.length = 851 from rfl]
  refine checkPairs_append_bridge 851 pChunk17 _ (by decide) (by simp) chk_p17 ?_ ?_
  · rw [head_append_left pChunk18 _ (by decide)]; exact chk_b17
  rw [show 851 + pChunk17.length = 901 from rfl]
  refine checkPairs_append_bridge 901 pChunk18 _ (by decide) (by simp) chk_p18 ?_ ?_
  · rw [head_append_left pChunk19 _ (by decide)]; exact chk_b18
  rw [show 901 + pChunk18.length = 951 from rfl]
  refine checkPairs_append_bridge 951 pChunk19 _ (by decide) (by simp) chk_p19 ?_ ?_
  · rw [head_append_left pChunk20 _ (by decide)]; exact chk_b19
  rw [show 951 + pChunk19.length = 1001 from rfl]
  refine checkPairs_append_bridge 1001 pChunk20 _ (by decide) (by simp) chk_p20 ?_ ?_
  · rw [head_append_left pChunk21 _ (by decide)]; exact chk_b20
  rw [show 1001 + pChunk20.length = 1051 from rfl]
  refine checkPairs_append_bridge 1051 pChunk21 _ (by decide) (by simp) chk_p21 ?_ ?_
  · rw [head_append_left pChunk22 _ (by decide)]; exact chk_b21
  rw [show 1051 + pChunk21.length = 1101 from rfl]
  refine checkPairs_append_bridge 1101 pChunk22 _ (by decide) (by simp) chk_p22 ?_ ?_
  · rw [head_append_left pChunk23 _ (by decide)]; exact chk_b22
  rw [show 1101 + pChunk22.length = 1151 from rfl]
  refine checkPairs_append_bridge 1151 pChunk23 _ (by decide) (by simp) chk_p23 ?_ ?_
  · rw [head_append_left pChunk24 _ (by decide)]; exact chk_b23
  rw [show 1151 + pChunk23.length = 1201 from rfl]
  refine checkPairs_append_bridge 1201 pChunk24 _ (by decide) (by simp) chk_p24 ?_ ?_
  · rw [head_append_left pChunk25 _ (by decide)]; exact chk_b24
  rw [show 1201 + pChunk24.length = 1251 from rfl]
  refine checkPairs_append_bridge 1251 pChunk25 _ (by decide) (by simp) chk_p25 ?_ ?_
  · rw [head_append_left pChunk26 _ (by decide)]; exact chk_b25
  rw [show 1251 + pChunk25.length = 1301 from rfl]
  refine checkPairs_append_bridge 1301 pChunk26 _ (by decide) (by simp) chk_p26 ?_ ?_
  · rw [head_append_left pChunk27 _ (by decide)]; exact chk_b26
  rw [show 1301 + pChunk26.length = 1351 from rfl]
  refine checkPairs_append_bridge 1351 pChunk27 _ (by decide) (by simp) chk_p27 ?_ ?_
  · rw [head_append_left pChunk28 _ (by decide)]; exact chk_b27
  rw [show 1351 + pChunk27.length = 1401 from rfl]
  refine checkPairs_append_bridge 1401 pChunk28 _ (by decide) (by simp) chk_p28 ?_ ?_
  · rw [head_append_left pChunk29 _ (by decide)]; exact chk_b28
  rw [show 1401 + pChunk28.length = 1451 from rfl]
  refine checkPairs_append_bridge 1451 pChunk29 _ (by decide) (by simp) chk_p29 ?_ ?_
  · rw [head_append_left pChunk30 _ (by decide)]; exact chk_b29
  rw [show 1451 + pChunk29.length = 1501 from rfl]
  refine checkPairs_append_bridge 1501 pChunk30 _ (by decide) (by simp) chk_p30 ?_ ?_
  · rw [head_append_left pChunk31 _ (by decide)]; exact chk_b30
  rw [show 1501 + pChunk30.length = 1551 from rfl]
  refine checkPairs_append_bridge 1551 pChunk31 _ (by decide) (by simp) chk_p31 ?_ ?_
  · rw [head_append_left pChunk32 _ (by decide)]; exact chk_b31
  rw [show 1551 + pChunk31.length = 1601 from rfl]
  refine checkPairs_append_bridge 1601 pChunk32 _ (by decide) (by simp) chk_p32 ?_ ?_
  · rw [head_append_left pChunk33 _ (by decide)]; exact chk_b32
  rw [show 1601 + pChunk32.length = 1651 from rfl]
  refine checkPairs_append_bridge 1651 pChunk33 _ (by decide) (by simp) chk_p33 ?_ ?_
  · rw [head_append_left pChunk34 _ (by decide)]; exact chk_b33
  rw [show 1651 + pChunk33.length = 1701 from rfl]
  refine checkPairs_append_bridge 1701 pChunk34 _ (by decide) (by simp) chk_p34 ?_ ?_
  · rw [head_append_left pChunk35 _ (by decide)]; exact chk_b34
  rw [show 1701 + pChunk34.length = 1751 from rfl]
  refine checkPairs_append_bridge 1751 pChunk35 _ (by decide) (by simp) chk_p35 ?_ ?_
  · rw [head_append_left pChunk36 _ (by decide)]; exact chk_b35
  rw [show 1751 + pChunk35.length = 1801 from rfl]
  refine checkPairs_append_bridge 1801 pChunk36 _ (by decide) (by simp) chk_p36 ?_ ?_
  · rw [head_append_left pChunk37 _ (by decide)]; exact chk_b36
  rw [show 1801 + pChunk36.length = 1851 from rfl]
  refine checkPairs_append_bridge 1851 pChunk37 _ (by decide) (by simp) chk_p37 ?_ ?_
  · rw [head_append_left pChunk38 _ (by decide)]; exact chk_b37
  rw [show 1851 + pChunk37.length = 1901 from rfl]
  refine checkPairs_append_bridge 1901 pChunk38 _ (by decide) (by simp) chk_p38 ?_ ?_
  · rw [head_append_left pChunk39 _ (by decide)]; exact chk_b38
  rw [show 1901 + pChunk38.length = 1951 from rfl]
  refine checkPairs_append_bridge 1951 pChunk39 _ (by decide) (by simp) chk_p39 ?_ ?_
  · rw [head_append_left pChunk40 _ (by decide)]; exact chk_b39
  rw [show 1951 + pChunk39.length = 2001 from rfl]
  refine checkPairs_append_bridge 2001 pChunk40 _ (by decide) (by simp) chk_p40 ?_ ?_
  · rw [head_append_left pChunk41 _ (by decide)]; exact chk_b40
  rw [show 2001 + pChunk40.length = 2051 from rfl]
  refine checkPairs_append_bridge 2051 pChunk41 _ (by decide) (by simp) chk_p41 ?_ ?_
  · rw [head_append_left pChunk42 _ (by decide)]; exact chk_b41
  rw [show 2051 + pChunk41.length = 2101 from rfl]
  refine checkPairs_append_bridge 2101 pChunk42 _ (by decide) (by simp) chk_p42 ?_ ?_
  · rw [head_append_left pChunk43 _ (by decide)]; exact chk_b42
  rw [show 2101 + pChunk42.length = 2151 from rfl]
  refine checkPairs_append_bridge 2151 pChunk43 _ (by decide) (by simp) chk_p43 ?_ ?_
  · rw [head_append_left pChunk44 _ (by decide)]; exact chk_b43
  rw [show 2151 + pChunk43.length = 2201 from rfl]
  refine checkPairs_append_bridge 2201 pChunk44 _ (by decide) (by simp) chk_p44 ?_ ?_
  · rw [head_append_left pChunk45 _ (by decide)]; exact chk_b44
  rw [show 2201 + pChunk44.length = 2251 from rfl]
  refine checkPairs_append_bridge 2251 pChunk45 _ (by decide) (by simp) chk_p45 ?_ ?_
  · rw [head_append_left pChunk46 _ (by decide)]; exact chk_b45
  rw [show 2251 + pChunk45.length = 2301 from rfl]
  refine checkPairs_append_bridge 2301 pChunk46 _ (by decide) (by simp) chk_p46 ?_ ?_
  · rw [head_append_left pChunk47 _ (by decide)]; exact chk_b46
  rw [show 2301 + pChunk46.length = 2351 from rfl]
  refine checkPairs_append_bridge 2351 pChunk47 _ (by decide) (by simp) chk_p47 ?_ ?_
  · rw [head_append_left pChunk48 _ (by decide)]; exact chk_b47
  rw [show 2351 + pChunk47.length = 2401 from rfl]
  refine checkPairs_append_bridge 2401 pChunk48 _ (by decide) (by simp) chk_p48 ?_ ?_
  · rw [head_append_left pChunk49 _ (by decide)]; exact chk_b48
  rw [show 2401 + pChunk48.length = 2451 from rfl]
  refine checkPairs_append_bridge 2451 pChunk49 _ (by decide) (by simp) chk_p49 ?_ ?_
  · rw [head_append_left pChunk50 _ (by decide)]; exact chk_b49
  rw [show 2451 + pChunk49.length = 2501 from rfl]
  refine checkPairs_append_bridge 2501 pChunk50 _ (by decide) (by simp) chk_p50 ?_ ?_
  · rw [head_append_left pChunk51 _ (by decide)]; exact chk_b50
  rw [show 2501 + pChunk50.length = 2551 from rfl]
  refine checkPairs_append_bridge 2551 pChunk51 _ (by decide) (by simp) chk_p51 ?_ ?_
  · rw [head_append_left pChunk52 _ (by decide)]; exact chk_b51
  rw [show 2551 + pChunk51.length = 2601 from rfl]
  refine checkPairs_append_bridge 2601 pChunk52 _ (by decide) (by simp) chk_p52 ?_ ?_
  · rw [head_append_left pChunk53 _ (by decide)]; exact chk_b52
  rw [show 2601 + pChunk52.length = 2651 from rfl]
  refine checkPairs_append_bridge 2651 pChunk53 _ (by decide) (by simp) chk_p53 ?_ ?_
  · rw [head_append_left pChunk54 _ (by decide)]; exact chk_b53
  rw [show 2651 + pChunk53.length = 2701 from rfl]
  refine checkPairs_append_bridge 2701 pChunk54 _ (by decide) (by simp) chk_p54 ?_ ?_
  · rw [head_append_left pChunk55 _ (by decide)]; exact chk_b54
  rw [show 2701 + pChunk54.length = 2751 from rfl]
  refine checkPairs_append_bridge 2751 pChunk55 _ (by decide) (by simp) chk_p55 ?_ ?_
  · rw [head_append_left pChunk56 _ (by decide)]; exact chk_b55
  rw [show 2751 + pChunk55.length = 2801 from rfl]
  refine checkPairs_append_bridge 2801 pChunk56 _ (by decide) (by simp) chk_p56 ?_ ?_
  · rw [head_append_left pChunk57 _ (by decide)]; exact chk_b56
  rw [show 2801 + pChunk56.length = 2851 from rfl]
  refine checkPairs_append_bridge 2851 pChunk57 _ (by decide) (by simp) chk_p57 ?_ ?_
  · rw [head_append_left pChunk58 _ (by decide)]; exact chk_b57
  rw [show 2851 + pChunk57.length = 2901 from rfl]
  refine checkPairs_append_bridge 2901 pChunk58 _ (by decide) (by simp) chk_p58 ?_ ?_
  · rw [head_append_left pChunk59 _ (by decide)]; exact chk_b58
  rw [show 2901 + pChunk58.length = 2951 from rfl]
  refine checkPairs_append_bridge 2951 pChunk59 [27457] (by decide) (by simp) chk_p59 chk_b59 (by decide)

theorem OMA.solution : OMA.R_oeis_a246810_R1.H1 := by
  intro n hn1 hn2
  have hidx : (n - 1) + 1 < primesList.length := by
    rw [primesList_len]
    omega
  have hchk := checkPairs_sound 1 primesList checkPairs_all (n - 1) hidx
  rw [show 1 + (n - 1) = n by omega] at hchk
  have hp1 := pr_eq_getD n hn1 (by omega)
  have hp2 := pr_eq_getD (n + 1) (by omega) (by omega)
  rw [show n + 1 - 1 = (n - 1) + 1 by omega] at hp2
  rw [← hp1, ← hp2] at hchk
  refine ⟨OMA.S_oeis_a246810.pr (n + 1), ?_, ?_, ?_⟩
  · exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n + 1 - 1)
  · exact checkStep_lt n (OMA.S_oeis_a246810.pr n) (OMA.S_oeis_a246810.pr (n + 1)) hchk
  · exact checkStep_sound n (OMA.S_oeis_a246810.pr n) (OMA.S_oeis_a246810.pr (n + 1)) hn1 hchk
