import NatCertificate

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 22115293200 =
      [0, 0, 6052606560, 6052606560, 15364308960, 15364308960, 42833831040, 42833831040, 47955267360, 47955267360, 73096863840, 73096863840, 75424789440, 75424789440, 81477396000, 93117024000, 93117024000, 103825481760, 103825481760, 126639152640, 126639152640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 9 22115293200 = 27469522080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 55 9 0 27469522080 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 55 9 1 27469522080 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 55 9 2 27469522080 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 55 9 3 27469522080 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 55 9 4 27469522080 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 55 9 5 27469522080 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 55 9 6 27469522080 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 55 9 7 27469522080 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 55 9 8 27469522080 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 55 9 9 27469522080 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 55 9 10 27469522080 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 55 9 11 27469522080 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 55 9 12 27469522080 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 55 9 13 27469522080 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 55 9 14 27469522080 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 55 9 15 27469522080 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 55 9 16 27469522080 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 55 9 17 27469522080 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 55 9 18 27469522080 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 55 9 19 27469522080 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 55 9 20 27469522080 = true := by
  decide +kernel

theorem exactSample_55_9 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((27469522080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 55 9 (by decide) 27469522080 22115293200 ?_ witnessGap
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
