import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 71891820000 =
      [0, 1780178400, 10133323200, 14515300800, 16158542400, 17801784000, 28072044000, 29167538400, 35329694400, 35877441600, 37931493600, 45326080800, 49160311200, 49160311200, 75862987200, 79149470400, 93664771200, 98594496000, 101744042400, 104482778400, 122969246400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 10 71891820000 = 26702676000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 10 0 26702676000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 10 1 26702676000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 10 2 26702676000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 10 3 26702676000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 10 4 26702676000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 10 5 26702676000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 10 6 26702676000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 10 7 26702676000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 10 8 26702676000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 10 9 26702676000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 10 10 26702676000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 10 11 26702676000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 10 12 26702676000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 10 13 26702676000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 10 14 26702676000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 10 15 26702676000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 10 16 26702676000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 10 17 26702676000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 10 18 26702676000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 10 19 26702676000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 10 20 26702676000 = true := by
  decide +kernel

theorem exactSample_53_10 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((26702676000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 10 (by decide) 26702676000 71891820000 ?_ witnessGap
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
