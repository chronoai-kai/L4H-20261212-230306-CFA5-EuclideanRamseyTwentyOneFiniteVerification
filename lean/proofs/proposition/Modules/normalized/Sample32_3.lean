import NatCertificate

private theorem witnessPoints :
    intSortedPoints (32 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 18993134160 =
      [0, 4546301760, 4929724800, 7531524000, 9886836960, 11228817600, 11228817600, 26839612800, 27798170400, 33713840160, 36562125600, 38205367200, 38780501760, 43984100160, 44175811680, 54802107360, 56308412160, 57458681280, 61840658880, 70467677280, 71234523360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 32 3 18993134160 = 15610795200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 32 3 0 15610795200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 32 3 1 15610795200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 32 3 2 15610795200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 32 3 3 15610795200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 32 3 4 15610795200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 32 3 5 15610795200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 32 3 6 15610795200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 32 3 7 15610795200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 32 3 8 15610795200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 32 3 9 15610795200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 32 3 10 15610795200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 32 3 11 15610795200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 32 3 12 15610795200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 32 3 13 15610795200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 32 3 14 15610795200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 32 3 15 15610795200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 32 3 16 15610795200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 32 3 17 15610795200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 32 3 18 15610795200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 32 3 19 15610795200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 32 3 20 15610795200 = true := by
  decide +kernel

theorem exactSample_32_3 :
    ramseyMaxGap ((32 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((15610795200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 32 3 (by decide) 15610795200 18993134160 ?_ witnessGap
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
