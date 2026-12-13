import NatCertificate

private theorem witnessPoints :
    intSortedPoints (28 * maximumGapScale : ℕ) 21
      (45 * (maximumGapScale / 10) : ℕ) 39109150080 =
      [0, 1862340480, 2560718160, 6518191680, 8380532160, 10242872640, 15597101520, 16761064320, 23046463440, 37945187280, 37945187280, 40040320320, 42833831040, 46558512000, 49119230160, 54706251600, 59594895360, 60293273040, 60526065600, 62155613520, 64017954000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 28 45 39109150080 = 14898723840 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 28 45 0 14898723840 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 28 45 1 14898723840 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 28 45 2 14898723840 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 28 45 3 14898723840 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 28 45 4 14898723840 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 28 45 5 14898723840 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 28 45 6 14898723840 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 28 45 7 14898723840 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 28 45 8 14898723840 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 28 45 9 14898723840 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 28 45 10 14898723840 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 28 45 11 14898723840 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 28 45 12 14898723840 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 28 45 13 14898723840 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 28 45 14 14898723840 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 28 45 15 14898723840 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 28 45 16 14898723840 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 28 45 17 14898723840 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 28 45 18 14898723840 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 28 45 19 14898723840 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 28 45 20 14898723840 = true := by
  decide +kernel

theorem exactSample_28_45 :
    ramseyMaxGap ((28 : ℕ) : ℝ) 21 (((45 : ℕ) : ℝ)/10) =
      ((14898723840 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 28 45 (by decide) 14898723840 39109150080 ?_ witnessGap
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
