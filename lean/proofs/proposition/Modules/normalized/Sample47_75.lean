import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (75 * (maximumGapScale / 10) : ℕ) 3297894600 =
      [0, 8147739600, 32978946000, 32978946000, 35694859200, 39380741400, 40544704200, 51796344600, 59750090400, 62078016000, 70031761800, 70419749400, 72165693600, 72941668800, 81089408400, 82641358800, 87879191400, 88655166600, 89819129400, 94086993000, 106114608600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 75 3297894600 = 24831206400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 75 0 24831206400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 75 1 24831206400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 75 2 24831206400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 75 3 24831206400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 75 4 24831206400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 75 5 24831206400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 75 6 24831206400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 75 7 24831206400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 75 8 24831206400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 75 9 24831206400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 75 10 24831206400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 75 11 24831206400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 75 12 24831206400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 75 13 24831206400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 75 14 24831206400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 75 15 24831206400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 75 16 24831206400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 75 17 24831206400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 75 18 24831206400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 75 19 24831206400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 75 20 24831206400 = true := by
  decide +kernel

theorem exactSample_47_75 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((75 : ℕ) : ℝ)/10) =
      ((24831206400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 75 (by decide) 24831206400 3297894600 ?_ witnessGap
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
