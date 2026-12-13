import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (18 * (maximumGapScale / 10) : ℕ) 13036383360 =
      [0, 6052606560, 6052606560, 31659788160, 31659788160, 32590958400, 32590958400, 48886437600, 48886437600, 65181916800, 65181916800, 66578672160, 90323513280, 90323513280, 92185853760, 99169630560, 99169630560, 99635215680, 99635215680, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 18 13036383360 = 25607181600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 18 0 25607181600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 18 1 25607181600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 18 2 25607181600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 18 3 25607181600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 18 4 25607181600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 18 5 25607181600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 18 6 25607181600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 18 7 25607181600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 18 8 25607181600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 18 9 25607181600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 18 10 25607181600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 18 11 25607181600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 18 12 25607181600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 18 13 25607181600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 18 14 25607181600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 18 15 25607181600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 18 16 25607181600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 18 17 25607181600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 18 18 25607181600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 18 19 25607181600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 18 20 25607181600 = true := by
  decide +kernel

theorem exactSample_47_18 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((18 : ℕ) : ℝ)/10) =
      ((25607181600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 18 (by decide) 25607181600 13036383360 ?_ witnessGap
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
