import NatCertificate

private theorem witnessPoints :
    intSortedPoints (63 * maximumGapScale : ℕ) 21
      (10 * (maximumGapScale / 10) : ℕ) 26771144400 =
      [0, 0, 2327925600, 2327925600, 10475665200, 10475665200, 45394549200, 45394549200, 48886437600, 48886437600, 76821544800, 76821544800, 83805321600, 83805321600, 86133247200, 101264763600, 101264763600, 117560242800, 117560242800, 138511573200, 138511573200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 63 10 26771144400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 63 10 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 63 10 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 63 10 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 63 10 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 63 10 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 63 10 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 63 10 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 63 10 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 63 10 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 63 10 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 63 10 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 63 10 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 63 10 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 63 10 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 63 10 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 63 10 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 63 10 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 63 10 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 63 10 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 63 10 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 63 10 20 34918884000 = true := by
  decide +kernel

theorem exactSample_63_10 :
    ramseyMaxGap ((63 : ℕ) : ℝ) 21 (((10 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 63 10 (by decide) 34918884000 26771144400 ?_ witnessGap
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
