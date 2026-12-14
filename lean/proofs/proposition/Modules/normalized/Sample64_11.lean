import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1092334320 (.node 631865520 (.node 465585120 (.node 402096240 (.leaf 287567280) .empty) (.leaf 620780160)) (.node 931170240 (.leaf 698377680) (.leaf 1008767760))) (.node 1596291840 (.node 1319157840 (.leaf 1114953840) (.leaf 1396755360)) (.node 1629547920 (.leaf 1603682080) (.leaf 1995364800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3527702640 (.node 2793510720 (.node 2394437760 (.node 2310018480 (.leaf 2222110800) .empty) (.leaf 2451168720)) (.node 3358864080 (.leaf 3259095840) (.leaf 3388425040))) (.node 3930086160 (.node 3703518000 (.leaf 3569485920) (.leaf 3724680960)) (.node 4190266080 (.leaf 4157010000) (.leaf 4345461120))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2198596400 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5742216480 (.node 4955155920 (.node 4888643760 (.node 4745386800 (.leaf 4655851200) .empty) (.leaf 4940375440)) (.node 5523532560 (.leaf 5509423920) (.leaf 5587021440))) (.node 6236390160 (.node 5819814000 (.leaf 5753301840) (.leaf 6130204080)) (.node 6717728160 (.leaf 6518191680) (.leaf 6725118400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 7914947040 (.node 7343547120 (.node 7116801120 (.leaf 7004939760) (.leaf 7320032720)) (.node 7515874080 (.leaf 7431454800) (.leaf 7572605040))) (.node 8690922240 (.node 8509861360 (.leaf 8380532160) (.leaf 8649138960)) (.node 8846117280 (.leaf 8824954320) (.leaf 8956387440))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6750984240 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4578253680 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10076592240 (.node 9866823120 (.node 9699690000 (.node 9466897440 (.leaf 9278446320) .empty) (.leaf 9777287520)) (.node 10010080080 (.leaf 9880750880) (.leaf 10061811760))) (.node 10874738160 (.node 10644968880 (.leaf 10630860240) (.leaf 10863652800)) (.node 11084507280 (.leaf 10941250320) (.leaf 11174042880))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12464983440 (.node 12126376080 (.node 11846554720 (.node 11639628000 (.leaf 11251640400) .empty) (.leaf 11872420560)) (.node 12260408160 (.leaf 12238237440) (.leaf 12441469040))) (.node 12694041360 (.node 12570798240 (.leaf 12552891120) (.leaf 12637310400)) (.node 13501968480 (.leaf 13036383360) (.leaf 13631297680))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11215123920 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 15002187200 (.node 14399882640 (.node 13967553600 (.node 13946390640 (.leaf 13812358560) .empty) (.leaf 14077823760)) (.node 14898723840 (.leaf 14821126320) (.leaf 14988259440))) (.node 15441906480 (.node 15198028560 (.leaf 15131516400) (.leaf 15209113920)) (.node 15766405200 (.leaf 15752296560) (.leaf 15829894080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 16797821040 (.node 16295479200 (.node 16062686640 (.leaf 15996174480) (.leaf 16205943600)) (.node 16373076720 (.leaf 16336560240) (.leaf 16761064320))) (.node 17381844480 (.node 17247812400 (.leaf 16993856880) (.leaf 17359673760)) (.node 17692234560 (.leaf 17562905360) (.leaf 17758746720))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15985089120 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13770575280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 9051522480 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 19521318960 (.node 18892011600 (.node 18623404800 (.node 18556892640 (.leaf 18157819680) .empty) (.leaf 18752734000)) (.node 19067826960 (.leaf 18933794880) (.leaf 19088989920))) (.node 20020160160 (.node 19942562640 (.leaf 19554575040) (.leaf 19979079120)) (.node 20123623520 (.leaf 20109695760) (.leaf 20252952720))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 21327379920 (.node 20887841520 (.node 20563342800 (.node 20549234160 (.leaf 20330550240) .empty) (.leaf 20873732880)) (.node 21117610800 (.leaf 21106525440) (.leaf 21184122960))) (.node 21882500640 (.node 21457996560 (.leaf 21416915520) (.leaf 21494513040)) (.node 21919257360 (.leaf 21915756720) (.leaf 22348085760))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 20319464880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 46791304560 (.node 22880183040 (.node 22684341680 (.node 22545064080 (.leaf 22503280800) .empty) (.leaf 22813670880)) (.node 46724792400 (.leaf 23279256000) (.leaf 46739572880))) (.node 47489682240 (.node 47024097120 (.leaf 46934561520) (.leaf 47334487200)) (.node 47637822960 (.leaf 47522938320) (.leaf 47749862160))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 49119230160 (.node 48163555440 (.node 48110462400 (.leaf 47976430320) (.leaf 48152245680)) (.node 48420852480 (.leaf 48321084240) (.leaf 48886437600))) (.node 49481351920 (.node 49369929840 (.leaf 49285510560) (.leaf 49457837520)) (.node 50050400400 (.leaf 49684583520) (.leaf 50083656480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 47955267360 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 22369248720 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 51277852080 (.node 50981570640 (.node 50587614000 (.node 50482729440 (.leaf 50360790480) .empty) (.leaf 50671180560)) (.node 51214363200 (.leaf 51059168160) (.leaf 51266094880))) (.node 51861009200 (.node 51679948320 (.leaf 51392381040) (.leaf 51846228720)) (.node 52455923520 (.leaf 52145533440) (.leaf 52611118560))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 53284991760 (.node 53076703680 (.node 52871298480 (.leaf 52759259280) (.leaf 53050837840)) (.node 53231898720 (.leaf 53097866640) (.leaf 53273682000))) (.node 54240666480 (.node 53542288800 (.leaf 53442520560) (.leaf 54007873920)) (.node 54579273840 (.leaf 54491366160) (.leaf 54602788240))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 52644374640 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 56004989040 (.node 55482226800 (.node 55205092800 (.node 55171836720 (.leaf 55034899920) .empty) (.leaf 55404629280)) (.node 55709050320 (.leaf 55604165760) (.leaf 55792616880))) (.node 56387531200 (.node 56180604480 (.leaf 56103006960) (.leaf 56335799520)) (.node 56513817360 (.leaf 56399288400) (.leaf 56801384640))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 58172274160 (.node 57577359840 (.node 56982445520 (.leaf 56967665040) (.leaf 57266969760)) (.node 57765810960 (.leaf 57732554880) (.leaf 57880695600))) (.node 58563956880 (.node 58353335040 (.leaf 58198140000) (.leaf 58395118320)) (.node 59129310240 (.leaf 58663725120) (.leaf 59362102800))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 56926734480 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 54806019840 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 50283192960 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 17815477680 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 60526065600 (.node 59927456160 (.node 59700710160 (.node 59612802480 (.leaf 59594895360) .empty) (.leaf 59724224560)) (.node 60293273040 (.leaf 60156336240) (.leaf 60326529120))) (.node 60914053200 (.node 60725602080 (.leaf 60603663120) (.leaf 60830486640)) (.node 61126425360 (.leaf 61124675040) (.leaf 61182117360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 62388406080 (.node 61922820960 (.node 61520724720 (.node 61508967520 (.leaf 61457235840) .empty) (.leaf 61635253680)) (.node 62089101360 (.leaf 62048170800) (.leaf 62103881840))) (.node 63002131920 (.node 62853991200 (.leaf 62698796160) (.leaf 62887247280)) (.node 63319576320 (.leaf 63293710480) (.leaf 63474771360))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 61224443280 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 64822146480 (.node 64483539120 (.node 63846422640 (.node 63798855120 (.leaf 63785161440) .empty) (.leaf 64250746560)) (.node 64716331680 (.leaf 64664600000) (.leaf 64734238800))) (.node 65414709360 (.node 65104319280 (.leaf 64871526720) (.leaf 65277772560)) (.node 65647501920 (.leaf 65447965440) (.leaf 65725099440))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 67169607120 (.node 66303553680 (.node 66035489520 (.leaf 65951922960) (.leaf 66246111360)) (.node 66642161040 (.leaf 66345879600) (.leaf 67044257280))) (.node 67820232480 (.node 67225318160 (.leaf 67210537680) (.leaf 67509842400)) (.node 68008683600 (.leaf 67975427520) (.leaf 68123568240))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 65847038400 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 63685393200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 69604975440 (.node 68906597760 (.node 68596207680 (.node 68441012640 (.leaf 68415146800) .empty) (.leaf 68806829520)) (.node 68967858960 (.leaf 68920291440) (.leaf 69372182880))) (.node 69943582800 (.node 69837768000 (.leaf 69786036320) (.leaf 69855675120)) (.node 70225755600 (.leaf 69992963040) (.leaf 70399208880))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 71467315920 (.node 71073359280 (.node 70846535760 (.node 70768938240 (.leaf 70569401760) .empty) (.leaf 70968474720)) (.node 71367547680 (.leaf 71156925840) (.leaf 71424990000))) (.node 72291043440 (.node 71766620640 (.leaf 71687856240) (.leaf 72165693600)) (.node 72562810320 (.leaf 72346754480) (.leaf 72631278720))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 70536145680 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 74028034080 (.node 73536583120 (.node 73245004560 (.node 73130119920 (.leaf 73096863840) .empty) (.leaf 73508727600)) (.node 73717644000 (.leaf 73562448960) (.leaf 73928265840))) (.node 75036801840 (.node 74726411760 (.leaf 74041727760) (.leaf 74959204320)) (.node 75114399360 (.leaf 75065019120) (.leaf 75347191920))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 76546426320 (.node 76097301280 (.node 75890374560 (.leaf 75657582000) (.leaf 76089911040)) (.node 76278362160 (.leaf 76194795600) (.leaf 76488984000))) (.node 77287129920 (.node 76809292560 (.leaf 76588752240) (.leaf 76888056960)) (.node 77468190800 (.leaf 77412479760) (.leaf 77684246640))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 75424789440 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 72941668800 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 68387291280 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 79049702160 (.node 78630163920 (.node 78251556240 (.node 78218300160 (.leaf 78063105120) .empty) (.leaf 78366440880)) (.node 78683885280 (.leaf 78658019440) (.leaf 78839080320))) (.node 79847848080 (.node 79163164080 (.leaf 79149470400) (.leaf 79529289840)) (.node 80158238160 (.leaf 80080640640) (.leaf 80186455440))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 81610420320 (.node 81218737600 (.node 81011810880 (.node 80779018320 (.leaf 80468628240) .empty) (.leaf 81211347360)) (.node 81326765520 (.leaf 81316231920) (.leaf 81399798480))) (.node 82533916080 (.node 82009493280 (.leaf 81667862640) (.leaf 82408566240)) (.node 82805682960 (.leaf 82589627120) (.leaf 82874151360))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 80235835680 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 84374370080 (.node 83779455760 (.node 83487877200 (.node 83372992560 (.leaf 83339736480) .empty) (.leaf 83751600240)) (.node 84171138480 (.leaf 83960516640) (.leaf 84270906720))) (.node 85357272000 (.node 84969284400 (.leaf 84650726160) (.leaf 85279674480)) (.node 85667662080 (.leaf 85590064560) (.leaf 85767430320))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 86789298960 (.node 86448201840 (.node 86159113040 (.leaf 86133247200) (.leaf 86340173920)) (.node 86731856640 (.leaf 86521234800) (.leaf 86754027360))) (.node 87530002560 (.node 87130929600 (.leaf 87064417440) (.leaf 87370723440)) (.node 87711063440 (.leaf 87655352400) (.leaf 87927119280))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 85900454640 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 83184541440 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 89292574800 (.node 88609313520 (.node 88461172800 (.node 88305977760 (.leaf 88270706160) .empty) (.leaf 88494428880)) (.node 88900892080 (.leaf 88873036560) (.leaf 89159550480))) (.node 90090720720 (.node 89495806400 (.leaf 89392343040) (.leaf 89702733120)) (.node 90401110800 (.leaf 90323513280) (.leaf 90478708320))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 91642671120 (.node 91254683520 (.node 90888866640 (.leaf 90789098400) (.leaf 91021890960)) (.node 91308404880 (.leaf 91280549360) (.leaf 91569638160))) (.node 92185853760 (.node 91875463680 (.leaf 91853292960) (.leaf 91910735280)) (.node 92492159760 (.leaf 92252365920) (.leaf 92651438880))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 90711500880 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 94022328400 (.node 93427414080 (.node 93117024000 (.node 93050511840 (.leaf 92832499760) .empty) (.leaf 93392142480)) (.node 93730749840 (.leaf 93582609120) (.leaf 93994472880))) (.node 94513779360 (.node 94280986800 (.leaf 94048194240) (.leaf 94414011120)) (.node 94824169440 (.leaf 94617242720) (.leaf 94901766960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 96429841200 (.node 96010302960 (.node 95600144640 (.leaf 95522547120) (.leaf 95910534720)) (.node 96376119840 (.leaf 96143327280) (.leaf 96401985680))) (.node 97032171600 (.node 96841704960 (.leaf 96691074480) (.leaf 96996900000)) (.node 97373802240 (.leaf 97307290080) (.leaf 97772875200))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 95212157040 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 92776788720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 87995587680 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 77752715040 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 59543163680 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 11 29176667520) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (11 * (maximumGapScale / 10) : ℕ) 68596207680 =
      [0, 0, 1551950400, 7061374320, 16373076720, 21416915520, 27624717120, 30651020400, 32280568320, 33754921200, 34763688960, 39962722800, 69139390320, 69139390320, 77830312560, 92185853760, 100876776000, 127492725360, 131605393920, 136571635200, 139287548400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 11 68596207680 = 29176667520 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 11 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 11 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 11 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 11 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 11 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 11 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 11 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 11 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 11 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 11 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 11 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 11 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 11 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 11 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 11 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 11 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 11 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 11 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 11 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 11 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 11 20 phases = true := by
  decide +kernel

theorem exactSample_64_11 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((11 : ℕ) : ℝ)/10) =
      ((29176667520 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 11 (by decide) 29176667520 68596207680 phases ?_ phasesBound witnessGap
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
