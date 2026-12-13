import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (127 * (maximumGapScale / 10) : ℕ) 7717968720 =
      [0, 3402352800, 18086191200, 19518760800, 20199231360, 29152791360, 37963094400, 39180778560, 50856220800, 80904368160, 80904368160, 84593234880, 85202076960, 85954176000, 86097432960, 91756082880, 101246856480, 111024144000, 112993927200, 113065555680, 123165171360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 127 7717968720 = 30048147360 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 127 0 30048147360 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 127 1 30048147360 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 127 2 30048147360 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 127 3 30048147360 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 127 4 30048147360 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 127 5 30048147360 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 127 6 30048147360 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 127 7 30048147360 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 127 8 30048147360 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 127 9 30048147360 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 127 10 30048147360 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 127 11 30048147360 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 127 12 30048147360 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 127 13 30048147360 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 127 14 30048147360 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 127 15 30048147360 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 127 16 30048147360 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 127 17 30048147360 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 127 18 30048147360 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 127 19 30048147360 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 127 20 30048147360 = true := by
  decide +kernel

theorem exactSample_53_127 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((127 : ℕ) : ℝ)/10) =
      ((30048147360 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 127 (by decide) 30048147360 7717968720 ?_ witnessGap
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
