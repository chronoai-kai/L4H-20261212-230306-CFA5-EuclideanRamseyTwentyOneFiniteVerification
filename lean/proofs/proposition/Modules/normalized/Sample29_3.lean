import NatCertificate

private theorem witnessPoints :
    intSortedPoints (29 * maximumGapScale : ℕ) 21
      (3 * (maximumGapScale / 10) : ℕ) 14200346160 =
      [0, 1396755360, 1862340480, 18157819680, 18157819680, 18623404800, 24676011360, 29331862560, 29331862560, 34918884000, 34918884000, 36315639360, 44230586400, 44230586400, 46558512000, 52611118560, 58198140000, 58198140000, 66578672160, 66578672160, 67044257280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 29 3 14200346160 = 16295479200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 29 3 0 16295479200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 29 3 1 16295479200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 29 3 2 16295479200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 29 3 3 16295479200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 29 3 4 16295479200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 29 3 5 16295479200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 29 3 6 16295479200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 29 3 7 16295479200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 29 3 8 16295479200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 29 3 9 16295479200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 29 3 10 16295479200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 29 3 11 16295479200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 29 3 12 16295479200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 29 3 13 16295479200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 29 3 14 16295479200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 29 3 15 16295479200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 29 3 16 16295479200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 29 3 17 16295479200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 29 3 18 16295479200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 29 3 19 16295479200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 29 3 20 16295479200 = true := by
  decide +kernel

theorem exactSample_29_3 :
    ramseyMaxGap ((29 : ℕ) : ℝ) 21 (((3 : ℕ) : ℝ)/10) =
      ((16295479200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 29 3 (by decide) 16295479200 14200346160 ?_ witnessGap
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
