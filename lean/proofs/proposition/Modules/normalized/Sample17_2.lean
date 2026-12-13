import NatCertificate

private theorem witnessPoints :
    intSortedPoints (17 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 7682154480 =
      [0, 1396755360, 2560718160, 2560718160, 11872420560, 11872420560, 12338005680, 16295479200, 16295479200, 17459442000, 17459442000, 19321782480, 22348085760, 27469522080, 27469522080, 29099070000, 31426995600, 34918884000, 34918884000, 38643564960, 38643564960] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 17 2 7682154480 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 17 2 0 9311702400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 17 2 1 9311702400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 17 2 2 9311702400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 17 2 3 9311702400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 17 2 4 9311702400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 17 2 5 9311702400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 17 2 6 9311702400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 17 2 7 9311702400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 17 2 8 9311702400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 17 2 9 9311702400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 17 2 10 9311702400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 17 2 11 9311702400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 17 2 12 9311702400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 17 2 13 9311702400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 17 2 14 9311702400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 17 2 15 9311702400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 17 2 16 9311702400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 17 2 17 9311702400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 17 2 18 9311702400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 17 2 19 9311702400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 17 2 20 9311702400 = true := by
  decide +kernel

theorem exactSample_17_2 :
    ramseyMaxGap ((17 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 17 2 (by decide) 9311702400 7682154480 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
