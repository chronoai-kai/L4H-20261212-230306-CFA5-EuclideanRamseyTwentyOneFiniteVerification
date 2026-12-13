import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (9 * (maximumGapScale / 10) : ℕ) 57111774720 =
      [0, 0, 775975200, 9234104880, 13889956080, 20485745280, 23589646080, 25917571680, 27547119600, 29099070000, 30418227840, 32202970800, 56568592080, 56568592080, 64173149040, 75424789440, 83029346400, 105299834640, 108170942880, 114456342000, 117172255200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 9 57111774720 = 24365621280 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 9 0 24365621280 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 9 1 24365621280 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 9 2 24365621280 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 9 3 24365621280 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 9 4 24365621280 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 9 5 24365621280 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 9 6 24365621280 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 9 7 24365621280 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 9 8 24365621280 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 9 9 24365621280 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 9 10 24365621280 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 9 11 24365621280 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 9 12 24365621280 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 9 13 24365621280 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 9 14 24365621280 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 9 15 24365621280 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 9 16 24365621280 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 9 17 24365621280 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 9 18 24365621280 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 9 19 24365621280 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 9 20 24365621280 = true := by
  decide +kernel

theorem exactSample_53_9 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((9 : ℕ) : ℝ)/10) =
      ((24365621280 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 9 (by decide) 24365621280 57111774720 ?_ witnessGap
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
