import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 31290058800 =
      [0, 8490081600, 9037828800, 13419806400, 17117100000, 19034215200, 19034215200, 45326080800, 46695448800, 56144088000, 61210749600, 64223359200, 65044980000, 73808935200, 74082808800, 90926035200, 94075581600, 95718823200, 102976473600, 117628711200, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 5 31290058800 = 26291865600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 5 0 26291865600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 5 1 26291865600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 5 2 26291865600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 5 3 26291865600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 5 4 26291865600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 5 5 26291865600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 5 6 26291865600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 5 7 26291865600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 5 8 26291865600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 5 9 26291865600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 5 10 26291865600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 5 11 26291865600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 5 12 26291865600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 5 13 26291865600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 5 14 26291865600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 5 15 26291865600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 5 16 26291865600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 5 17 26291865600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 5 18 26291865600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 5 19 26291865600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 5 20 26291865600 = true := by
  decide +kernel

theorem exactSample_53_5 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((26291865600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 5 (by decide) 26291865600 31290058800 ?_ witnessGap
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
