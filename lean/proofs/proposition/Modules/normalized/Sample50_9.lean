import NatCertificate

private theorem witnessPoints :
    intSortedPoints (50 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 68027159200 =
      [0, 3129766640, 4759314560, 9854885040, 12932920000, 20071891840, 21339318000, 32823750960, 33729055360, 41385344000, 41928526640, 43558074560, 45756670960, 45937731840, 46273987760, 46273987760, 73070998000, 75424789440, 88357709440, 98393655360, 100385325040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 50 9 68027159200 = 26797010240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 50 9 0 26797010240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 50 9 1 26797010240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 50 9 2 26797010240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 50 9 3 26797010240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 50 9 4 26797010240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 50 9 5 26797010240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 50 9 6 26797010240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 50 9 7 26797010240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 50 9 8 26797010240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 50 9 9 26797010240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 50 9 10 26797010240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 50 9 11 26797010240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 50 9 12 26797010240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 50 9 13 26797010240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 50 9 14 26797010240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 50 9 15 26797010240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 50 9 16 26797010240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 50 9 17 26797010240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 50 9 18 26797010240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 50 9 19 26797010240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 50 9 20 26797010240 = true := by
  decide +kernel

theorem exactSample_50_9 :
    ramseyMaxGap ((50 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((26797010240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 50 9 (by decide) 26797010240 68027159200 ?_ witnessGap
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
