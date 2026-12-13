import NatCertificate

private theorem witnessPoints :
    intSortedPoints (57 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 33754921200 =
      [0, 0, 0, 18623404800, 18623404800, 20951330400, 20951330400, 27935107200, 27935107200, 53542288800, 53542288800, 60526065600, 67509842400, 76821544800, 76821544800, 90789098400, 90789098400, 95444949600, 97772875200, 104756652000, 111740428800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 57 5 33754921200 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 57 5 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 57 5 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 57 5 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 57 5 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 57 5 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 57 5 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 57 5 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 57 5 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 57 5 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 57 5 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 57 5 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 57 5 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 57 5 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 57 5 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 57 5 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 57 5 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 57 5 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 57 5 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 57 5 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 57 5 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 57 5 20 25607181600 = true := by
  decide +kernel

theorem exactSample_57_5 :
    ramseyMaxGap ((57 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 57 5 (by decide) 25607181600 33754921200 ?_ witnessGap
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
