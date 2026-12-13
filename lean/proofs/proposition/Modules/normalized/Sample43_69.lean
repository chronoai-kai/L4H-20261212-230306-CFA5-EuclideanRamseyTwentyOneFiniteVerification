import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (69 * (maximumGapScale / 10) : ℕ) 60758858160 =
      [0, 465585120, 5121436320, 8380532160, 14433138720, 20951330400, 23279256000, 30728617920, 54007873920, 54007873920, 58198140000, 60991650720, 67509842400, 73562448960, 79149470400, 87530002560, 88461172800, 88926757920, 90789098400, 95444949600, 99169630560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 69 60758858160 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 69 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 69 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 69 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 69 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 69 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 69 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 69 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 69 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 69 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 69 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 69 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 69 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 69 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 69 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 69 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 69 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 69 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 69 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 69 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 69 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 69 20 23279256000 = true := by
  decide +kernel

theorem exactSample_43_69 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((69 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 69 (by decide) 23279256000 60758858160 ?_ witnessGap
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
