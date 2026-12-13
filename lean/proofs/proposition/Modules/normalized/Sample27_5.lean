import NatCertificate

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 4655851200, 4655851200, 6983776800, 6983776800, 13967553600, 13967553600, 20951330400, 20951330400, 25607181600, 25607181600, 25607181600, 25607181600, 25607181600, 27935107200, 27935107200, 41902660800, 41902660800, 48886437600, 55870214400, 55870214400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 5 36082846800 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 27 5 0 13967553600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 27 5 1 13967553600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 27 5 2 13967553600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 27 5 3 13967553600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 27 5 4 13967553600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 27 5 5 13967553600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 27 5 6 13967553600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 27 5 7 13967553600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 27 5 8 13967553600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 27 5 9 13967553600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 27 5 10 13967553600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 27 5 11 13967553600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 27 5 12 13967553600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 27 5 13 13967553600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 27 5 14 13967553600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 27 5 15 13967553600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 27 5 16 13967553600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 27 5 17 13967553600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 27 5 18 13967553600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 27 5 19 13967553600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 27 5 20 13967553600 = true := by
  decide +kernel

theorem exactSample_27_5 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 27 5 (by decide) 13967553600 36082846800 ?_ witnessGap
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
