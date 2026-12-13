import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 78761482800 =
      [0, 1551950400, 8147739600, 14743528800, 17071454400, 19787367600, 31426995600, 33366933600, 41126685600, 42290648400, 45782536800, 46170524400, 46558512000, 51602350800, 51602350800, 78761482800, 83805321600, 98548850400, 107084577600, 111352441200, 130751821200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 10 78761482800 = 27159132000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 10 0 27159132000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 10 1 27159132000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 10 2 27159132000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 10 3 27159132000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 10 4 27159132000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 10 5 27159132000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 10 6 27159132000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 10 7 27159132000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 10 8 27159132000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 10 9 27159132000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 10 10 27159132000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 10 11 27159132000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 10 12 27159132000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 10 13 27159132000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 10 14 27159132000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 10 15 27159132000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 10 16 27159132000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 10 17 27159132000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 10 18 27159132000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 10 19 27159132000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 10 20 27159132000 = true := by
  decide +kernel

theorem exactSample_57_10 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((27159132000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 10 (by decide) 27159132000 78761482800 ?_ witnessGap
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
