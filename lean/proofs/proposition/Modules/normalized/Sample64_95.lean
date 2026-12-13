import NatCertificate

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (95 * (maximumGapScale / 10) : ℕ) 26771144400 =
      [0, 0, 4655851200, 6983776800, 6983776800, 9311702400, 9311702400, 18623404800, 18623404800, 53542288800, 53542288800, 58198140000, 58198140000, 69837768000, 69837768000, 86133247200, 86133247200, 100100800800, 100100800800, 135019684800, 135019684800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 95 26771144400 = 34918884000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 64 95 0 34918884000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 64 95 1 34918884000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 64 95 2 34918884000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 64 95 3 34918884000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 64 95 4 34918884000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 64 95 5 34918884000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 64 95 6 34918884000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 64 95 7 34918884000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 64 95 8 34918884000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 64 95 9 34918884000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 64 95 10 34918884000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 64 95 11 34918884000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 64 95 12 34918884000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 64 95 13 34918884000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 64 95 14 34918884000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 64 95 15 34918884000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 64 95 16 34918884000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 64 95 17 34918884000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 64 95 18 34918884000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 64 95 19 34918884000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 64 95 20 34918884000 = true := by
  decide +kernel

theorem exactSample_64_95 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((95 : ℕ) : ℝ)/10) =
      ((34918884000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 64 95 (by decide) 34918884000 26771144400 ?_ witnessGap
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
