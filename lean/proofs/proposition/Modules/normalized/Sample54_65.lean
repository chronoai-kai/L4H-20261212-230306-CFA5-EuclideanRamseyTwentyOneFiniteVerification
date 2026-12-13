import NatCertificate

private theorem witnessPoints :
    intSortedPoints (54 * maximumGapScale : ℕ) 21
      (65 * (maximumGapScale / 10) : ℕ) 4988412000 =
      [0, 7316337600, 17792002800, 23944377600, 35916566400, 40406137200, 53874849600, 55205092800, 67676122800, 69172646400, 71168011200, 99601959600, 99601959600, 100267081200, 103592689200, 105588054000, 107084577600, 112239270000, 115066036800, 123047496000, 125541702000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 54 65 4988412000 = 28433948400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 54 65 0 28433948400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 54 65 1 28433948400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 54 65 2 28433948400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 54 65 3 28433948400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 54 65 4 28433948400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 54 65 5 28433948400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 54 65 6 28433948400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 54 65 7 28433948400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 54 65 8 28433948400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 54 65 9 28433948400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 54 65 10 28433948400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 54 65 11 28433948400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 54 65 12 28433948400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 54 65 13 28433948400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 54 65 14 28433948400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 54 65 15 28433948400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 54 65 16 28433948400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 54 65 17 28433948400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 54 65 18 28433948400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 54 65 19 28433948400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 54 65 20 28433948400 = true := by
  decide +kernel

theorem exactSample_54_65 :
    ramseyMaxGap ((54 : ℕ) : ℝ) 21 (((65 : ℕ) : ℝ)/10) =
      ((28433948400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 54 65 (by decide) 28433948400 4988412000 ?_ witnessGap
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
