import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (71 * (maximumGapScale / 10) : ℕ) 89824672080 =
      [0, 3658168800, 4655851200, 5986094400, 14765699520, 17758746720, 20685281760, 37978443360, 42900343200, 42966855360, 46891072800, 46891072800, 80280177120, 97905899520, 99901264320, 100233825120, 104823164160, 107749699200, 120520033920, 121517716320, 129698712000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 71 89824672080 = 33389104320 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 71 0 33389104320 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 71 1 33389104320 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 71 2 33389104320 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 71 3 33389104320 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 71 4 33389104320 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 71 5 33389104320 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 71 6 33389104320 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 71 7 33389104320 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 71 8 33389104320 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 71 9 33389104320 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 71 10 33389104320 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 71 11 33389104320 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 71 12 33389104320 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 71 13 33389104320 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 71 14 33389104320 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 71 15 33389104320 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 71 16 33389104320 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 71 17 33389104320 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 71 18 33389104320 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 71 19 33389104320 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 71 20 33389104320 = true := by
  decide +kernel

theorem exactSample_62_71 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((71 : ℕ) : ℝ)/10) =
      ((33389104320 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 71 (by decide) 33389104320 89824672080 ?_ witnessGap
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
