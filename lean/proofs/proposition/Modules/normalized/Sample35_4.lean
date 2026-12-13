import NatCertificate

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 16528271760 =
      [0, 465585120, 1629547920, 1629547920, 20252952720, 20252952720, 23512048560, 30263032800, 30263032800, 31426995600, 31426995600, 35151676560, 44696171520, 52611118560, 52611118560, 57034177200, 64017954000, 67509842400, 67509842400, 74959204320, 74959204320] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 4 16528271760 = 18623404800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 35 4 0 18623404800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 35 4 1 18623404800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 35 4 2 18623404800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 35 4 3 18623404800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 35 4 4 18623404800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 35 4 5 18623404800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 35 4 6 18623404800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 35 4 7 18623404800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 35 4 8 18623404800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 35 4 9 18623404800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 35 4 10 18623404800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 35 4 11 18623404800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 35 4 12 18623404800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 35 4 13 18623404800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 35 4 14 18623404800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 35 4 15 18623404800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 35 4 16 18623404800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 35 4 17 18623404800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 35 4 18 18623404800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 35 4 19 18623404800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 35 4 20 18623404800 = true := by
  decide +kernel

theorem exactSample_35_4 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((18623404800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 35 4 (by decide) 18623404800 16528271760 ?_ witnessGap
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
