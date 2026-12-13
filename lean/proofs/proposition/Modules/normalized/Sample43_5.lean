import NatCertificate

private theorem witnessPoints :
    intSortedPoints (43 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 19787367600 =
      [0, 2327925600, 4655851200, 4655851200, 27935107200, 27935107200, 30263032800, 39574735200, 39574735200, 41902660800, 41902660800, 46558512000, 55870214400, 67509842400, 67509842400, 72165693600, 79149470400, 86133247200, 86133247200, 95444949600, 95444949600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 43 5 19787367600 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 43 5 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 43 5 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 43 5 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 43 5 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 43 5 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 43 5 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 43 5 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 43 5 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 43 5 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 43 5 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 43 5 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 43 5 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 43 5 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 43 5 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 43 5 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 43 5 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 43 5 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 43 5 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 43 5 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 43 5 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 43 5 20 23279256000 = true := by
  decide +kernel

theorem exactSample_43_5 :
    ramseyMaxGap ((43 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 43 5 (by decide) 23279256000 19787367600 ?_ witnessGap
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
