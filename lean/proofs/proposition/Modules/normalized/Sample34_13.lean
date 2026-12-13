import NatCertificate

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (13 * (maximumGapScale / 10) : ℕ) 9544494960 =
      [0, 3724680960, 3724680960, 22348085760, 22348085760, 23279256000, 23279256000, 34918884000, 34918884000, 46558512000, 46558512000, 47955267360, 64716331680, 64716331680, 66578672160, 71234523360, 71234523360, 71700108480, 71700108480, 76821544800, 76821544800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 13 9544494960 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 34 13 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 34 13 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 34 13 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 34 13 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 34 13 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 34 13 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 34 13 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 34 13 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 34 13 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 34 13 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 34 13 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 34 13 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 34 13 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 34 13 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 34 13 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 34 13 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 34 13 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 34 13 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 34 13 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 34 13 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 34 13 20 18623404800 = true := by
  decide +kernel

theorem exactSample_34_13 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((13 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 34 13 (by decide) 18623404800 9544494960 ?_ witnessGap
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
