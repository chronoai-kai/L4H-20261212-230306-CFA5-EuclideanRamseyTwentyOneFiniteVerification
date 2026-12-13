import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (67 * (maximumGapScale / 10) : ℕ) 15829894080 =
      [0, 0, 232792560, 6983776800, 6983776800, 38643564960, 38643564960, 39807527760, 53775081360, 53775081360, 61690028400, 61690028400, 69372182880, 77519922480, 77519922480, 79149470400, 85202076960, 85202076960, 101264763600, 101264763600, 101963141280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 67 15829894080 = 31659788160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 67 0 31659788160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 67 1 31659788160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 67 2 31659788160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 67 3 31659788160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 67 4 31659788160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 67 5 31659788160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 67 6 31659788160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 67 7 31659788160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 67 8 31659788160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 67 9 31659788160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 67 10 31659788160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 67 11 31659788160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 67 12 31659788160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 67 13 31659788160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 67 14 31659788160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 67 15 31659788160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 67 16 31659788160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 67 17 31659788160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 67 18 31659788160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 67 19 31659788160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 67 20 31659788160 = true := by
  decide +kernel

theorem exactSample_57_67 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((67 : ℕ) : ℝ)/10) =
      ((31659788160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 67 (by decide) 31659788160 15829894080 ?_ witnessGap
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
