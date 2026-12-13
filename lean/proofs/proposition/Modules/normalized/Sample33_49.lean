import NatCertificate

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (49 * (maximumGapScale / 10) : ℕ) 13734761040 =
      [0, 0, 2327925600, 3724680960, 3724680960, 5121436320, 5121436320, 9777287520, 9777287520, 27935107200, 27935107200, 30263032800, 30263032800, 36315639360, 36315639360, 44696171520, 44696171520, 51679948320, 51679948320, 69837768000, 69837768000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 49 13734761040 = 18157819680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 33 49 0 18157819680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 33 49 1 18157819680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 33 49 2 18157819680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 33 49 3 18157819680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 33 49 4 18157819680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 33 49 5 18157819680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 33 49 6 18157819680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 33 49 7 18157819680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 33 49 8 18157819680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 33 49 9 18157819680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 33 49 10 18157819680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 33 49 11 18157819680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 33 49 12 18157819680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 33 49 13 18157819680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 33 49 14 18157819680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 33 49 15 18157819680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 33 49 16 18157819680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 33 49 17 18157819680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 33 49 18 18157819680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 33 49 19 18157819680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 33 49 20 18157819680 = true := by
  decide +kernel

theorem exactSample_33_49 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((49 : ℕ) : ℝ)/10) =
      ((18157819680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 33 49 (by decide) 18157819680 13734761040 ?_ witnessGap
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
