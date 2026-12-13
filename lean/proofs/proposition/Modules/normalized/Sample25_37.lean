import NatCertificate

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (37 * (maximumGapScale / 10) : ℕ) 10941250320 =
      [0, 0, 1396755360, 1396755360, 1862340480, 1862340480, 2327925600, 6052606560, 6052606560, 18623404800, 18623404800, 20951330400, 20951330400, 25141596480, 25141596480, 31659788160, 31659788160, 38643564960, 38643564960, 51214363200, 51214363200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 37 10941250320 = 12570798240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 25 37 0 12570798240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 25 37 1 12570798240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 25 37 2 12570798240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 25 37 3 12570798240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 25 37 4 12570798240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 25 37 5 12570798240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 25 37 6 12570798240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 25 37 7 12570798240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 25 37 8 12570798240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 25 37 9 12570798240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 25 37 10 12570798240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 25 37 11 12570798240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 25 37 12 12570798240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 25 37 13 12570798240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 25 37 14 12570798240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 25 37 15 12570798240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 25 37 16 12570798240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 25 37 17 12570798240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 25 37 18 12570798240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 25 37 19 12570798240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 25 37 20 12570798240 = true := by
  decide +kernel

theorem exactSample_25_37 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((37 : ℕ) : ℝ)/10) =
      ((12570798240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 25 37 (by decide) 12570798240 10941250320 ?_ witnessGap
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
