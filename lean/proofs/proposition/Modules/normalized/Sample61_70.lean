import NatCertificate

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (70 * (maximumGapScale / 10) : ℕ) 87463490400 =
      [0, 7316337600, 9311702400, 11972188800, 16960600800, 22946695200, 24609499200, 38244492000, 43898025600, 48221316000, 51879484800, 51879484800, 85135564800, 99435679200, 103426408800, 104091530400, 109079942400, 110742746400, 123712617600, 125707982400, 133689441600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 70 87463490400 = 33256080000 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 61 70 0 33256080000 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 61 70 1 33256080000 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 61 70 2 33256080000 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 61 70 3 33256080000 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 61 70 4 33256080000 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 61 70 5 33256080000 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 61 70 6 33256080000 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 61 70 7 33256080000 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 61 70 8 33256080000 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 61 70 9 33256080000 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 61 70 10 33256080000 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 61 70 11 33256080000 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 61 70 12 33256080000 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 61 70 13 33256080000 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 61 70 14 33256080000 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 61 70 15 33256080000 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 61 70 16 33256080000 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 61 70 17 33256080000 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 61 70 18 33256080000 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 61 70 19 33256080000 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 61 70 20 33256080000 = true := by
  decide +kernel

theorem exactSample_61_70 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((70 : ℕ) : ℝ)/10) =
      ((33256080000 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 61 70 (by decide) 33256080000 87463490400 ?_ witnessGap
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
