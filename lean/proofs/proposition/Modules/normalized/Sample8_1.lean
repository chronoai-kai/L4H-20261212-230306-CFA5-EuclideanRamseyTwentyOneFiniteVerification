import NatCertificate

private theorem witnessPoints :
    intSortedPoints (8 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 3325608000 =
      [0, 931170240, 1064194560, 1596291840, 1762572240, 2560718160, 6551447760, 6551447760, 7083545040, 7981459200, 8912629440, 9477982800, 9744031440, 10542177360, 11041018560, 13701504960, 14366626560, 14798955600, 15065004240, 17559210240, 17958283200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 8 1 3325608000 = 3990729600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 8 1 0 3990729600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 8 1 1 3990729600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 8 1 2 3990729600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 8 1 3 3990729600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 8 1 4 3990729600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 8 1 5 3990729600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 8 1 6 3990729600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 8 1 7 3990729600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 8 1 8 3990729600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 8 1 9 3990729600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 8 1 10 3990729600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 8 1 11 3990729600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 8 1 12 3990729600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 8 1 13 3990729600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 8 1 14 3990729600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 8 1 15 3990729600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 8 1 16 3990729600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 8 1 17 3990729600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 8 1 18 3990729600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 8 1 19 3990729600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 8 1 20 3990729600 = true := by
  decide +kernel

theorem exactSample_8_1 :
    ramseyMaxGap ((8 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((3990729600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 8 1 (by decide) 3990729600 3325608000 ?_ witnessGap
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
