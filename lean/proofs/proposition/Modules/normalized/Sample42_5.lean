import NatCertificate

private theorem witnessPoints :
    intSortedPoints (42 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 0, 4655851200, 8147739600, 8147739600, 31426995600, 31426995600, 31426995600, 41902660800, 41902660800, 45394549200, 45394549200, 50050400400, 55870214400, 69837768000, 69837768000, 73329656400, 77985507600, 88461172800, 88461172800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 42 5 18623404800 = 23279256000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 42 5 0 23279256000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 42 5 1 23279256000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 42 5 2 23279256000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 42 5 3 23279256000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 42 5 4 23279256000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 42 5 5 23279256000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 42 5 6 23279256000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 42 5 7 23279256000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 42 5 8 23279256000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 42 5 9 23279256000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 42 5 10 23279256000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 42 5 11 23279256000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 42 5 12 23279256000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 42 5 13 23279256000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 42 5 14 23279256000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 42 5 15 23279256000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 42 5 16 23279256000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 42 5 17 23279256000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 42 5 18 23279256000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 42 5 19 23279256000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 42 5 20 23279256000 = true := by
  decide +kernel

theorem exactSample_42_5 :
    ramseyMaxGap ((42 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((23279256000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 42 5 (by decide) 23279256000 18623404800 ?_ witnessGap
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
