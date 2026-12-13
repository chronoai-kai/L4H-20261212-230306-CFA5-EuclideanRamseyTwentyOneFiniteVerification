import NatCertificate

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 26305559280 =
      [0, 2095133040, 2095133040, 16993856880, 16993856880, 17459442000, 18157819680, 24443218800, 24443218800, 44230586400, 44230586400, 48420852480, 54706251600, 62853991200, 62853991200, 74028034080, 74028034080, 77519922480, 77752715040, 84503699280, 89392343040] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 4 26305559280 = 19787367600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 45 4 0 19787367600 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 45 4 1 19787367600 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 45 4 2 19787367600 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 45 4 3 19787367600 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 45 4 4 19787367600 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 45 4 5 19787367600 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 45 4 6 19787367600 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 45 4 7 19787367600 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 45 4 8 19787367600 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 45 4 9 19787367600 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 45 4 10 19787367600 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 45 4 11 19787367600 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 45 4 12 19787367600 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 45 4 13 19787367600 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 45 4 14 19787367600 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 45 4 15 19787367600 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 45 4 16 19787367600 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 45 4 17 19787367600 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 45 4 18 19787367600 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 45 4 19 19787367600 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 45 4 20 19787367600 = true := by
  decide +kernel

theorem exactSample_45_4 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((19787367600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 45 4 (by decide) 19787367600 26305559280 ?_ witnessGap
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
