import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 50050400400 =
      [0, 0, 13967553600, 13967553600, 32590958400, 32590958400, 41902660800, 41902660800, 41902660800, 41902660800, 74493619200, 74493619200, 95444949600, 95444949600, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 132691759200, 132691759200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 5 50050400400 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 5 0 32590958400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 5 1 32590958400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 5 2 32590958400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 5 3 32590958400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 5 4 32590958400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 5 5 32590958400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 5 6 32590958400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 5 7 32590958400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 5 8 32590958400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 5 9 32590958400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 5 10 32590958400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 5 11 32590958400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 5 12 32590958400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 5 13 32590958400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 5 14 32590958400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 5 15 32590958400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 5 16 32590958400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 5 17 32590958400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 5 18 32590958400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 5 19 32590958400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 5 20 32590958400 = true := by
  decide +kernel

theorem exactSample_63_5 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 5 (by decide) 32590958400 50050400400 ?_ witnessGap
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
