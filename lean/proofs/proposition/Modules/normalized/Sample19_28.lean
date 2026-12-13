import NatCertificate

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (28 * (maximumGapScale / 10) : ℕ) 8247507840 =
      [0, 1662804000, 1995364800, 3392120160, 5054924160, 5187948480, 10641945600, 11373579360, 12836846880, 14300114400, 16960600800, 17027112960, 17625722400, 20951330400, 22348085760, 23944377600, 25474157280, 29464886880, 29664423360, 39641247360, 39641247360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 28 8247507840 = 9976824000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 19 28 0 9976824000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 19 28 1 9976824000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 19 28 2 9976824000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 19 28 3 9976824000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 19 28 4 9976824000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 19 28 5 9976824000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 19 28 6 9976824000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 19 28 7 9976824000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 19 28 8 9976824000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 19 28 9 9976824000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 19 28 10 9976824000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 19 28 11 9976824000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 19 28 12 9976824000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 19 28 13 9976824000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 19 28 14 9976824000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 19 28 15 9976824000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 19 28 16 9976824000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 19 28 17 9976824000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 19 28 18 9976824000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 19 28 19 9976824000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 19 28 20 9976824000 = true := by
  decide +kernel

theorem exactSample_19_28 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((28 : ℕ) : ℝ)/10) =
      ((9976824000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 19 28 (by decide) 9976824000 8247507840 ?_ witnessGap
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
