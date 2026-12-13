import NatCertificate

private theorem witnessPoints :
    intSortedPoints (21 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 28318530240 =
      [0, 575134560, 1232431200, 4436752320, 5751345600, 7175488320, 7668460800, 11913501600, 12242149920, 14789174400, 14953498560, 15802506720, 18486468000, 19636737120, 19636737120, 30673843200, 31659788160, 37411133760, 38890051200, 40998877920, 41820498720] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 21 4 28318530240 = 11037106080 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 21 4 0 11037106080 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 21 4 1 11037106080 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 21 4 2 11037106080 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 21 4 3 11037106080 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 21 4 4 11037106080 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 21 4 5 11037106080 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 21 4 6 11037106080 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 21 4 7 11037106080 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 21 4 8 11037106080 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 21 4 9 11037106080 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 21 4 10 11037106080 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 21 4 11 11037106080 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 21 4 12 11037106080 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 21 4 13 11037106080 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 21 4 14 11037106080 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 21 4 15 11037106080 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 21 4 16 11037106080 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 21 4 17 11037106080 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 21 4 18 11037106080 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 21 4 19 11037106080 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 21 4 20 11037106080 = true := by
  decide +kernel

theorem exactSample_21_4 :
    ramseyMaxGap ((21 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((11037106080 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 21 4 (by decide) 11037106080 28318530240 ?_ witnessGap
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
