import NatCertificate

private theorem witnessPoints :
    intSortedPoints (41 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 0, 21882500640, 21882500640, 23512048560, 23512048560, 38643564960, 38643564960, 44230586400, 50283192960, 50283192960, 57034177200, 57034177200, 74260826640, 74260826640, 79382262960, 79382262960, 89392343040, 89392343040, 90556305840, 90556305840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 41 6 19787367600 = 21882500640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 41 6 0 21882500640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 41 6 1 21882500640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 41 6 2 21882500640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 41 6 3 21882500640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 41 6 4 21882500640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 41 6 5 21882500640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 41 6 6 21882500640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 41 6 7 21882500640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 41 6 8 21882500640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 41 6 9 21882500640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 41 6 10 21882500640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 41 6 11 21882500640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 41 6 12 21882500640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 41 6 13 21882500640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 41 6 14 21882500640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 41 6 15 21882500640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 41 6 16 21882500640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 41 6 17 21882500640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 41 6 18 21882500640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 41 6 19 21882500640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 41 6 20 21882500640 = true := by
  decide +kernel

theorem exactSample_41_6 :
    ramseyMaxGap ((41 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((21882500640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 41 6 (by decide) 21882500640 19787367600 ?_ witnessGap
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
