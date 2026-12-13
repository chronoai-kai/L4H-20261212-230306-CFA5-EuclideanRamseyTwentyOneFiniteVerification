import NatCertificate

private theorem witnessPoints :
    intSortedPoints (65 * maximumGapScale : ℕ) 21
      (157 * (maximumGapScale / 10) : ℕ) 93815401680 =
      [0, 3724680960, 18157819680, 20951330400, 37246809600, 53542288800, 87995587680, 87995587680, 88461172800, 97772875200, 99169630560, 99169630560, 117793035360, 120120960960, 124776812160, 129432663360, 130363833600, 144331387200, 146193727680, 148056068160, 148987238400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 65 157 93815401680 = 34453298880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 65 157 0 34453298880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 65 157 1 34453298880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 65 157 2 34453298880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 65 157 3 34453298880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 65 157 4 34453298880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 65 157 5 34453298880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 65 157 6 34453298880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 65 157 7 34453298880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 65 157 8 34453298880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 65 157 9 34453298880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 65 157 10 34453298880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 65 157 11 34453298880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 65 157 12 34453298880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 65 157 13 34453298880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 65 157 14 34453298880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 65 157 15 34453298880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 65 157 16 34453298880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 65 157 17 34453298880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 65 157 18 34453298880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 65 157 19 34453298880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 65 157 20 34453298880 = true := by
  decide +kernel

theorem exactSample_65_157 :
    ramseyMaxGap ((65 : ℕ) : ℝ) 21 (((157 : ℕ) : ℝ)/10) =
      ((34453298880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 65 157 (by decide) 34453298880 93815401680 ?_ witnessGap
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
