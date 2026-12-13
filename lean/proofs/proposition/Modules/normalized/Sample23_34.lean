import NatCertificate

private theorem witnessPoints :
    intSortedPoints (23 * maximumGapScale : ℕ) 21
      (34 * (maximumGapScale / 10) : ℕ) 10242872640 =
      [0, 0, 465585120, 465585120, 1396755360, 1396755360, 2327925600, 5121436320, 5121436320, 16295479200, 16295479200, 18623404800, 18623404800, 22348085760, 22348085760, 28400692320, 28400692320, 35384469120, 35384469120, 46558512000, 46558512000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 23 34 10242872640 = 11174042880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 23 34 0 11174042880 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 23 34 1 11174042880 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 23 34 2 11174042880 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 23 34 3 11174042880 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 23 34 4 11174042880 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 23 34 5 11174042880 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 23 34 6 11174042880 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 23 34 7 11174042880 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 23 34 8 11174042880 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 23 34 9 11174042880 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 23 34 10 11174042880 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 23 34 11 11174042880 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 23 34 12 11174042880 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 23 34 13 11174042880 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 23 34 14 11174042880 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 23 34 15 11174042880 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 23 34 16 11174042880 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 23 34 17 11174042880 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 23 34 18 11174042880 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 23 34 19 11174042880 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 23 34 20 11174042880 = true := by
  decide +kernel

theorem exactSample_23_34 :
    ramseyMaxGap ((23 : ℕ) : ℝ) 21 (((34 : ℕ) : ℝ)/10) =
      ((11174042880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 23 34 (by decide) 11174042880 10242872640 ?_ witnessGap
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
