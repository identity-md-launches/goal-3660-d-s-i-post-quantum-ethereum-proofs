import K32Exact

/-!
# K32 baseline replay (wave 4, second-holder)

Imports the accepted `K32Exact` (git archive de429538e1683e38b16eb1fead32632aac32bc0d, unchanged) and
replays, against the *real* `K32Exact.check` (not the core-only copy in `search/CoreCheck.lean`):

1. verified small masks lifted to `PolyRMFE` through `K32Exact.lift` (6/8 encoder of keccak-proving
   PR #103 with the decoder of `search/decoder.py`; the 7/9 witness of `search/search.c`, both taken
   verbatim from `search/CoreCheck.lean`);
2. corrupted controls that must evaluate to `false`;
3. the antecedent of `K32Exact.result`: its exact type, and that the trivial / random (32, 51)
   candidates do NOT satisfy it. `result` is an implication; it is not `PolyRMFE 32 51`.

Only `decide +kernel` is used (no `native_decide`, no `bv_decide`, no `sorry`).
-/

open K32Exact

namespace K32Replay

/-- (6, 8) from `search/CoreCheck.lean` `T.w68`, now through `K32Exact.check`. -/
theorem ok68 : check 6 8 [129, 254, 114, 116, 92, 210]
    [23, 14, 54, 50, 58, 14, 42, 22, 14, 54, 50, 58, 14, 42, 22] = true := by decide +kernel

theorem polyRMFE_6_8 : PolyRMFE 6 8 :=
  lift 6 8 [129, 254, 114, 116, 92, 210]
    [23, 14, 54, 50, 58, 14, 42, 22, 14, 54, 50, 58, 14, 42, 22] (by decide +kernel)

/-- (7, 9) from `search/CoreCheck.lean` `T.w79`, now through `K32Exact.check`. -/
theorem ok79 : check 7 9 [129, 232, 254, 228, 258, 92, 58]
    [7, 14, 110, 76, 102, 36, 108, 6, 14, 110, 76, 102, 36, 108, 6, 14, 126] = true := by
  decide +kernel

theorem polyRMFE_7_9 : PolyRMFE 7 9 :=
  lift 7 9 [129, 232, 254, 228, 258, 92, 58]
    [7, 14, 110, 76, 102, 36, 108, 6, 14, 110, 76, 102, 36, 108, 6, 14, 126] (by decide +kernel)

/-! ## Corrupted controls -/

/-- `T.bad68`: first decoder column zeroed. -/
theorem bad68_col0 : check 6 8 [129, 254, 114, 116, 92, 210]
    [0, 14, 54, 50, 58, 14, 42, 22, 14, 54, 50, 58, 14, 42, 22] = false := by decide +kernel

/-- One encoder bit flipped (mask 0: 129 → 128). -/
theorem bad68_mask0 : check 6 8 [128, 254, 114, 116, 92, 210]
    [23, 14, 54, 50, 58, 14, 42, 22, 14, 54, 50, 58, 14, 42, 22] = false := by decide +kernel

/-- Last decoder column dropped (14 columns instead of 2·8−1 = 15). -/
theorem bad68_short : check 6 8 [129, 254, 114, 116, 92, 210]
    [23, 14, 54, 50, 58, 14, 42, 22, 14, 54, 50, 58, 14, 42] = false := by decide +kernel

/-- Valid (7, 9) data presented at width 8: mask 258 ≥ 2^8, so the shape test fails. -/
theorem bad79_width : check 7 8 [129, 232, 254, 228, 258, 92, 58]
    [7, 14, 110, 76, 102, 36, 108, 6, 14, 110, 76, 102, 36, 108, 6] = false := by decide +kernel

/-- One decoder bit flipped in column 16 (126 → 127). -/
theorem bad79_col16 : check 7 9 [129, 232, 254, 228, 258, 92, 58]
    [7, 14, 110, 76, 102, 36, 108, 6, 14, 110, 76, 102, 36, 108, 6, 14, 127] = false := by
  decide +kernel

/-! ## The antecedent of `K32Exact.result` -/

/-- The selected theorem is exactly the (32, 51) instance of the conditional lift. -/
example : @result = fun masks cols h => lift 32 51 masks cols h := rfl

/-- The trivial candidate does not satisfy the antecedent. -/
theorem antecedent_empty : check 32 51 [] [] = false := by decide +kernel

/-- The random (32, 51) data of `search/CoreCheck.lean` `T.full3251` (0 of 1,024 pairs pass there)
does not satisfy the antecedent either. -/
theorem antecedent_random : check 32 51
    [2134402568467512, 889063173131575, 108729892840528, 1849344509292339, 211963232620587,
     1312320237980152, 2048467721061493, 483456583159541, 193535682367704, 941639082403674,
     541922093566863, 1240846506194905, 133102859799078, 1273289555874991, 2133465406471203,
     1420041700913241, 1312793808565941, 139302744690089, 1318523078771919, 111666558458388,
     497833852263116, 1253494995343280, 299882598667979, 943816012191126, 1217516473804452,
     1285583001854400, 1261587838577208, 1535733486430255, 232057859216779, 1286237828923281,
     423048432833863, 219392823882243]
    [2352544553, 3058492450, 269676599, 2423943363, 255985076, 2658625969, 884585951, 2132084004,
     2922295636, 2283721058, 1836494974, 3338172184, 1349251823, 1999744784, 2514969041,
     3966150535, 1946412080, 1552984408, 1287489453, 1066984055, 3411833895, 772092314,
     3002158228, 3349342752, 1048386555, 351564607, 2467131055, 1289560149, 2255701793,
     2126508550, 3758686919, 1475216845, 3132943648, 1927728186, 1236683272, 2615459068,
     4209818936, 314395342, 507088656, 2198734780, 1795823848, 708506836, 3251895551,
     1469118510, 652768597, 4008365026, 2100080514, 1811180649, 168393879, 4131840500,
     2869965264, 333377414, 3283806878, 2396917114, 2461127666, 3389133662, 3760148567,
     3514800842, 1347535308, 1460814402, 2986270863, 1504004731, 2552799181, 2133201995,
     2490630939, 3422624989, 1959386986, 295334609, 3607634174, 401991735, 4057374422,
     1159380353, 2036236841, 2993772869, 2852512026, 279172786, 260573195, 3140305423,
     3012885302, 1329753547, 2779397249, 2482260147, 4265314571, 2925891379, 3530140069,
     1914012528, 1222328495, 3077892946, 1656961615, 3809809032, 2871841566, 1490376253,
     96907015, 4040054837, 1982966162, 1526706729, 721762278, 2623879480, 502922616,
     2120395274, 253207296] = false := by decide +kernel

end K32Replay

#check @K32Exact.result
#check @K32Exact.lift
#print K32Exact.PolyRMFE

#print axioms K32Exact.PolyRMFE
#print axioms K32Exact.check
#print axioms K32Exact.bitZ_clmul
#print axioms K32Exact.bitZ_decode
#print axioms K32Exact.coeff_P
#print axioms K32Exact.coeff_PP
#print axioms K32Exact.emb
#print axioms K32Exact.proj
#print axioms K32Exact.lift
#print axioms K32Exact.result
#print axioms K32Replay.ok68
#print axioms K32Replay.polyRMFE_6_8
#print axioms K32Replay.ok79
#print axioms K32Replay.polyRMFE_7_9
#print axioms K32Replay.bad68_col0
#print axioms K32Replay.bad68_mask0
#print axioms K32Replay.bad68_short
#print axioms K32Replay.bad79_width
#print axioms K32Replay.bad79_col16
#print axioms K32Replay.antecedent_empty
#print axioms K32Replay.antecedent_random
