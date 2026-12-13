import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 28633484880 =
      [0, 10010080080, 10010080080, 13501968480, 15131516400, 17459442000, 17459442000, 39574735200, 39574735200, 48420852480, 52378326000, 58198140000, 58198140000, 69372182880, 69372182880, 73096863840, 79847848080, 82175773680, 89392343040, 104523859440, 104523859440] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 4 28633484880 = 22115293200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 4 0 22115293200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 4 1 22115293200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 4 2 22115293200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 4 3 22115293200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 4 4 22115293200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 4 5 22115293200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 4 6 22115293200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 4 7 22115293200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 4 8 22115293200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 4 9 22115293200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 4 10 22115293200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 4 11 22115293200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 4 12 22115293200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 4 13 22115293200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 4 14 22115293200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 4 15 22115293200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 4 16 22115293200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 4 17 22115293200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 4 18 22115293200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 4 19 22115293200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 4 20 22115293200 = true := by
  decide +kernel

theorem exactSample_47_4 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((22115293200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 4 (by decide) 22115293200 28633484880 ?_ witnessGap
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
