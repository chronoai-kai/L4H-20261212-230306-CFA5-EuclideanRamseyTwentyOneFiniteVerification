import NatCertificate

private theorem witnessPoints :
    intSortedPoints (56 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 8147739600, 8147739600, 32590958400, 37246809600, 37246809600, 45394549200, 55870214400, 64017954000, 69837768000, 73329656400, 74493619200, 82641358800, 88461172800, 88461172800, 107084577600, 110576466000, 110576466000, 129199870800, 129199870800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 56 5 18623404800 = 24443218800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 56 5 0 24443218800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 56 5 1 24443218800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 56 5 2 24443218800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 56 5 3 24443218800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 56 5 4 24443218800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 56 5 5 24443218800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 56 5 6 24443218800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 56 5 7 24443218800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 56 5 8 24443218800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 56 5 9 24443218800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 56 5 10 24443218800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 56 5 11 24443218800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 56 5 12 24443218800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 56 5 13 24443218800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 56 5 14 24443218800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 56 5 15 24443218800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 56 5 16 24443218800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 56 5 17 24443218800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 56 5 18 24443218800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 56 5 19 24443218800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 56 5 20 24443218800 = true := by
  decide +kernel

theorem exactSample_56_5 :
    ramseyMaxGap ((56 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((24443218800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 56 5 (by decide) 24443218800 18623404800 ?_ witnessGap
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
