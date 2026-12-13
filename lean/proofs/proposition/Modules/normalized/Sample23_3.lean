import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 34569695160 =
      [0, 0, 1280359080, 7100173080, 8147739600, 11174042880, 12803590800, 13618364760, 17110253160, 17692234560, 18274215960, 20020160160, 20369349000, 21533311800, 21649708080, 23861237400, 35151676560, 35151676560, 45045360360, 46558512000, 50632381800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 3 34569695160 = 11290439160 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 3 0 11290439160 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 3 1 11290439160 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 3 2 11290439160 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 3 3 11290439160 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 3 4 11290439160 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 3 5 11290439160 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 3 6 11290439160 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 3 7 11290439160 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 3 8 11290439160 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 3 9 11290439160 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 3 10 11290439160 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 3 11 11290439160 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 3 12 11290439160 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 3 13 11290439160 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 3 14 11290439160 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 3 15 11290439160 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 3 16 11290439160 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 3 17 11290439160 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 3 18 11290439160 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 3 19 11290439160 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 3 20 11290439160 = true := by
  decide +kernel

theorem exactSample_23_3 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((11290439160 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 3 (by decide) 11290439160 34569695160 ?_ witnessGap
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
