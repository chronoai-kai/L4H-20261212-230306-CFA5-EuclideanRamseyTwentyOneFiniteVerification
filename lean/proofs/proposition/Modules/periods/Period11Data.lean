import TableIntervals

def accepted11 : List (ℕ × ℤ) :=
  []

def rejected11_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,3558400560),
  (2,14898723840),
  (3,10941250320),
  (4,6052606560),
  (5,1163962800),
  (6,1862340480),
  (7,18623404800),
  (8,1163962800),
  (9,698377680),
  (10,0),
  (11,2560718160),
  (12,931170240),
  (13,1163962800),
  (14,5354228880),
  (15,1163962800),
  (16,6052606560),
  (17,10475665200),
  (18,14433138720),
  (19,9544494960)]

def rejected11_1 : List (ℕ × ℤ) :=
  [(20,0),
  (21,17459442000),
  (22,0),
  (23,8147739600),
  (24,10708457760),
  (25,1163962800),
  (26,4811046240),
  (27,15131516400),
  (28,23279256000),
  (29,3647083440),
  (30,0),
  (31,2095133040),
  (32,4655851200),
  (33,2560718160),
  (34,20951330400),
  (35,1163962800),
  (36,3259095840),
  (37,15597101520),
  (38,2327925600),
  (39,6750984240)]

def rejected11_2 : List (ℕ × ℤ) :=
  [(40,0),
  (41,7449361920),
  (42,931170240),
  (43,11872420560),
  (44,0),
  (45,1163962800),
  (46,12105213120),
  (47,4190266080),
  (48,19787367600),
  (49,2327925600),
  (50,0),
  (51,4888643760),
  (52,465585120),
  (53,20718537840),
  (54,66512160)]

def rejected11 : List (ℕ × ℤ) := rejected11_0 ++ rejected11_1 ++ rejected11_2

theorem checked_keys_11 : (accepted11.map Prod.fst).toFinset ∪
    (rejected11.map Prod.fst).toFinset = Finset.range (5*11) := by
  decide +kernel

theorem period_card_11 : (tablePeriodIntervals 11 accepted11).card = 0 := by
  decide +kernel

theorem admissible_11 : ∀ entry ∈ accepted11, tableEntryAdmissible 11 entry := by
  simp [accepted11]

private theorem rejection_0 : rejectionChecks 11 rejected11_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 11 rejected11_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 11 rejected11_2 = true := by
  decide +kernel

theorem checked_rejections_11 : ∀ entry ∈ rejected11,
    (((11-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((11 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 11 (by decide)
  simp only [rejected11, rejectionChecks_append,
    show (rejectionChecks 11 rejected11_0) = true from rejection_0, show (rejectionChecks 11 rejected11_1) = true from rejection_1, show (rejectionChecks 11 rejected11_2) = true from rejection_2, Bool.and_true]
