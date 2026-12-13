import NatCertificate

private theorem witnessPoints :
    intSortedPoints (59 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 36082846800 =
      [0, 11639628000, 11639628000, 16295479200, 18623404800, 20951330400, 20951330400, 48886437600, 48886437600, 60526065600, 65181916800, 72165693600, 72165693600, 86133247200, 86133247200, 90789098400, 100100800800, 102428726400, 111740428800, 130363833600, 130363833600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 59 5 36082846800 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 59 5 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 59 5 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 59 5 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 59 5 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 59 5 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 59 5 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 59 5 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 59 5 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 59 5 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 59 5 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 59 5 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 59 5 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 59 5 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 59 5 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 59 5 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 59 5 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 59 5 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 59 5 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 59 5 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 59 5 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 59 5 20 27935107200 = true := by
  decide +kernel

theorem exactSample_59_5 :
    ramseyMaxGap ((59 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 59 5 (by decide) 27935107200 36082846800 ?_ witnessGap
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
