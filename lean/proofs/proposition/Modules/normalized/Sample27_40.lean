import NatCertificate

private theorem witnessPoints :
    intSortedPoints (27 * maximumGapScale : ℕ) 21
      (40 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 2327925600, 2327925600, 2327925600, 2327925600, 2327925600, 6983776800, 6983776800, 20951330400, 20951330400, 23279256000, 23279256000, 27935107200, 27935107200, 34918884000, 34918884000, 41902660800, 41902660800, 55870214400, 55870214400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 27 40 11639628000 = 13967553600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 27 40 0 13967553600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 27 40 1 13967553600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 27 40 2 13967553600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 27 40 3 13967553600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 27 40 4 13967553600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 27 40 5 13967553600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 27 40 6 13967553600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 27 40 7 13967553600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 27 40 8 13967553600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 27 40 9 13967553600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 27 40 10 13967553600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 27 40 11 13967553600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 27 40 12 13967553600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 27 40 13 13967553600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 27 40 14 13967553600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 27 40 15 13967553600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 27 40 16 13967553600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 27 40 17 13967553600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 27 40 18 13967553600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 27 40 19 13967553600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 27 40 20 13967553600 = true := by
  decide +kernel

theorem exactSample_27_40 :
    ramseyMaxGap ((27 : ℕ) : ℝ) 21 (((40 : ℕ) : ℝ)/10) =
      ((13967553600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 27 40 (by decide) 13967553600 11639628000 ?_ witnessGap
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
