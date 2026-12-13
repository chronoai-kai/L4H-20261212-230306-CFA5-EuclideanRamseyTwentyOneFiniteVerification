import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 6983776800, 6983776800, 17459442000, 17459442000, 47722474800, 47722474800, 53542288800, 53542288800, 81477396000, 81477396000, 83805321600, 83805321600, 90789098400, 103592689200, 103592689200, 115232317200, 115232317200, 140839498800, 140839498800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 10 24443218800 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 10 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 10 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 10 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 10 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 10 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 10 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 10 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 10 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 10 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 10 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 10 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 10 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 10 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 10 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 10 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 10 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 10 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 10 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 10 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 10 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 10 20 30263032800 = true := by
  decide +kernel

theorem exactSample_61_10 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 10 (by decide) 30263032800 24443218800 ?_ witnessGap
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
