import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (134 * (maximumGapScale / 10) : ℕ) 14665931280 =
      [0, 0, 30030240240, 32590958400, 33289336080, 33289336080, 43066623600, 43066623600, 59362102800, 59362102800, 62853991200, 62853991200, 69372182880, 69372182880, 82175773680, 82175773680, 82408566240, 82408566240, 101963141280, 101963141280, 111507636240] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 134 14665931280 = 30030240240 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 134 0 30030240240 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 134 1 30030240240 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 134 2 30030240240 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 134 3 30030240240 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 134 4 30030240240 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 134 5 30030240240 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 134 6 30030240240 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 134 7 30030240240 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 134 8 30030240240 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 134 9 30030240240 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 134 10 30030240240 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 134 11 30030240240 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 134 12 30030240240 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 134 13 30030240240 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 134 14 30030240240 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 134 15 30030240240 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 134 16 30030240240 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 134 17 30030240240 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 134 18 30030240240 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 134 19 30030240240 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 134 20 30030240240 = true := by
  decide +kernel

theorem exactSample_55_134 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((134 : ℕ) : ℝ)/10) =
      ((30030240240 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 134 (by decide) 30030240240 14665931280 ?_ witnessGap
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
