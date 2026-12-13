import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 0, 27935107200, 27935107200, 30263032800, 39574735200, 46558512000, 46558512000, 55870214400, 55870214400, 60526065600, 72165693600, 72165693600, 76821544800, 88461172800, 95444949600, 95444949600, 109412503200, 109412503200, 111740428800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 5 24443218800 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 5 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 5 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 5 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 5 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 5 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 5 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 5 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 5 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 5 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 5 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 5 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 5 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 5 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 5 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 5 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 5 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 5 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 5 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 5 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 5 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 5 20 27935107200 = true := by
  decide +kernel

theorem exactSample_49_5 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 5 (by decide) 27935107200 24443218800 ?_ witnessGap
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
