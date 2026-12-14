import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 581981400 (.node 232792560 (.node 196978320 (.leaf 105814800) .empty) (.leaf 336255920)) (.node 805820400 (.leaf 672511840) (.leaf 807927120))) (.node 1363499280 (.node 1163962800 (.node 1097450640 (.leaf 1008767760) .empty) (.leaf 1310989680)) (.node 1655413760 (.leaf 1396755360) (.leaf 1745944200))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2948705760 (.node 2603044080 (.node 2302059760 (.node 2232069840 (.leaf 1841177520) .empty) (.leaf 2560718160)) (.node 2726998560 (.leaf 2638315680) (.leaf 2860022880))) (.node 3491888400 (.node 3364910640 (.leaf 3084501420) (.leaf 3456074160)) (.node 4064916240 (.leaf 3841077240) (.leaf 4067022960))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1784742960 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5005040040 (.node 4570085520 (.node 4356546480 (.node 4267863600 (.leaf 4190266080) .empty) (.leaf 4423058640)) (.node 4655851200 (.leaf 4622595120) (.leaf 4914509600))) (.node 5491165680 (.node 5100273360 (.leaf 5043838800) (.leaf 5121436320)) (.node 5587021440 (.leaf 5561155600) (.leaf 5819814000))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 6750984240 (.node 6207801600 (.node 5986094400 (.node 5897411520 (.leaf 5862139920) .empty) (.leaf 6119118720)) (.node 6624006480 (.leaf 6343597260) (.leaf 6715170000))) (.node 7526959440 (.node 7349593680 (.leaf 7324012080) (.leaf 7449361920)) (.node 7682154480 (.leaf 7615642320) (.leaf 7881690960))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5853070080 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4090497840 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 8820251440 (.node 8359369200 (.node 8264135880 (.node 8173605440 (.leaf 7932854160) .empty) (.leaf 8302934640)) (.node 8417288880 (.leaf 8380532160) (.leaf 8750261520))) (.node 9121235760 (.node 9078909840 (.leaf 8846117280) (.leaf 9112165920)) (.node 9245190240 (.leaf 9156507360) (.leaf 9466897440))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 10786055280 (.node 10583107920 (.node 10010080080 (.node 9974265840 (.leaf 9602693100) .empty) (.leaf 10174404240)) (.node 10630860240 (.leaf 10608689520) (.leaf 10708457760))) (.node 11191950000 (.node 10941250320 (.leaf 10874738160) (.leaf 11174042880)) (.node 11562030480 (.leaf 11523231720) (.leaf 11618465040))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 9492763280 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 12504286080 (.node 12338005680 (.node 12079347280 (.node 12009357360 (.leaf 11676384720) .empty) (.leaf 12105213120)) (.node 12380331600 (.leaf 12371261760) (.leaf 12415603200))) (.node 13269175920 (.node 12751859120 (.leaf 12725993280) (.leaf 12861788940)) (.node 13842203760 (.leaf 13433500080) (.leaf 13867785360))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 14877560880 (.node 14433138720 (.node 14133834000 (.node 14115694320 (.leaf 14045151120) .empty) (.leaf 14200346160)) (.node 14665931280 (.leaf 14451045840) (.leaf 14782327560))) (.node 15497333280 (.node 15338443120 (.leaf 14898723840) (.leaf 15364308960)) (.node 15597101520 (.leaf 15523588080) (.leaf 15630357600))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 13889956080 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 11639628000 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 7914947040 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 17126881200 (.node 16528271760 (.node 16010954960 (.node 15763381920 (.leaf 15674699040) .empty) (.leaf 16120884780)) (.node 16692595920 (.leaf 16657600960) (.leaf 17101299600))) (.node 17459442000 (.node 17374790160 (.node 17304246960 (.leaf 17149051920) .empty) (.leaf 17392929840)) (.node 17710141680 (.leaf 17692234560) (.leaf 18041423400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 18898523280 (.node 18756429120 (.node 18318983760 (.node 18157819680 (.leaf 18136656720) .empty) (.leaf 18623404800)) (.node 18856197360 (.leaf 18782683920) (.leaf 18889453440))) (.node 19916696800 (.node 19270050800 (.leaf 18933794880) (.leaf 19787367600)) (.node 19961962020 (.leaf 19951691760) (.leaf 20360395440))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 18116738640 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 21375834480 (.node 20718537840 (.node 20633886000 (.node 20563342800 (.leaf 20408147760) .empty) (.leaf 20652025680)) (.node 20969237520 (.leaf 20951330400) (.leaf 21300519240))) (.node 21882500640 (.node 21416915520 (.leaf 21395752560) (.leaf 21578079600)) (.node 22148549280 (.leaf 22015524960) (.leaf 22192890720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 23822438640 (.node 23221057860 (.node 23046463440 (.node 22629887280 (.leaf 22529146640) .empty) (.leaf 23175792640)) (.node 23645072880 (.leaf 23379024240) (.leaf 23667243600))) (.node 24158694560 (.node 23911121520 (.leaf 23892981840) (.leaf 23977633680)) (.node 24228333360 (.leaf 24210426240) (.leaf 24494950480))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 22270488240 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 20385977040 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 25529584080 (.node 25141596480 (.node 24676011360 (.node 24654848400 (.leaf 24634930320) .empty) (.leaf 24837175440)) (.node 25407645120 (.leaf 25274620800) (.leaf 25451986560))) (.node 26305559280 (.node 25888983120 (.leaf 25788242480) (.leaf 26059073040)) (.node 26480153700 (.leaf 26390211120) (.leaf 26638120080))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 27818710920 (.node 27236729520 (.node 27152077680 (.node 27081534480 (.leaf 26926339440) .empty) (.leaf 27170217360)) (.node 27487429200 (.leaf 27417790400) (.leaf 27754046320))) (.node 28096271280 (.node 27913944240 (.leaf 27894026160) (.leaf 27935107200)) (.node 28400692320 (.leaf 28167899760) (.leaf 28533716640))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 26904168720 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 29739249540 (.node 29564655120 (.node 29047338320 (.node 28788679920 (.leaf 28711082400) .empty) (.leaf 29318168880)) (.node 29719850160 (.leaf 29649306960) (.leaf 29736186480))) (.node 30340630320 (.node 30163264560 (.leaf 29897215920) (.leaf 30185435280)) (.node 30495825360 (.leaf 30411173520) (.leaf 30676886240))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31964209200 (.node 31271800560 (.node 31173040080 (.node 31077806760 (.leaf 31013142160) .empty) (.leaf 31194203040)) (.node 31659788160 (.leaf 31355367120) (.leaf 31792812480))) (.node 32241769560 (.node 32047775760 (.leaf 31970178240) (.leaf 32125373280)) (.node 32577264720 (.leaf 32306434160) (.leaf 32823750960))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 30746525040 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 28705113360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 24559615080 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 15639427440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33670269360 (.node 33156311760 (.node 32998345380 (.node 32995282320 (.leaf 32978946000) .empty) (.leaf 33134141040)) (.node 33444531120 (.leaf 33422360400) (.leaf 33599726160))) (.node 34453298880 (.node 34272238000 (.node 34001407440 (.leaf 33754921200) .empty) (.leaf 34336902600)) (.node 34608493920 (.leaf 34530896400) (.leaf 34614462960))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 70594343820 (.node 70369865280 (.node 70236840960 (.node 70148158080 (.leaf 34918884000) .empty) (.leaf 70249631760)) (.node 70493819760 (.leaf 70458548160) (.leaf 70536145680))) (.node 71467315920 (.node 71312120880 (.leaf 70794804080) (.leaf 71350919640)) (.node 71733364560 (.leaf 71700108480) (.leaf 71932901040))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34785859680 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 72760607920 (.node 72373981680 (.node 72288936720 (.node 72165693600 (.leaf 72088096080) .empty) (.leaf 72291043440)) (.node 72514882440 (.leaf 72424352000) (.leaf 72631278720))) (.node 73096863840 (.node 72899885520 (.leaf 72864071280) (.leaf 72991049040)) (.node 73407253920 (.leaf 73362912480) (.leaf 73495936800))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 74726411760 (.node 73795241520 (.node 73717644000 (.node 73713079440 (.leaf 73628961120) .empty) (.leaf 73752915600)) (.node 74053899920 (.leaf 73853439660) (.leaf 74571216720))) (.node 75258509040 (.node 74992460400 (.leaf 74959204320) (.leaf 75191996880)) (.node 75424789440 (.leaf 75347191920) (.leaf 75488278320))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 73508727600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 71999413200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 76355959680 (.node 76019703760 (.node 75773978280 (.node 75683447840 (.leaf 75633077520) .empty) (.leaf 75890374560)) (.node 76250144880 (.leaf 76158981360) (.leaf 76278362160))) (.node 76767823440 (.node 76666349760 (.leaf 76622008320) (.leaf 76755032640)) (.node 76976739840 (.leaf 76972175280) (.leaf 77012011440))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 78606287760 (.node 78218300160 (.node 77985507600 (.node 77312995760 (.leaf 77112535500) .empty) (.leaf 78140702640)) (.node 78451092720 (.leaf 78251556240) (.leaf 78517604880))) (.node 79149470400 (.node 78747374160 (.leaf 78683885280) (.leaf 79033074120)) (.node 79418077200 (.leaf 79278799600) (.leaf 79480280880))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 77054337360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 80271107280 (.node 80014128480 (.node 79881104160 (.node 79615055520 (.leaf 79537458000) .empty) (.leaf 79925445600)) (.node 80231271120 (.leaf 80026919280) (.leaf 80235835680))) (.node 80635761360 (.node 80371631340 (.leaf 80313433200) (.leaf 80572091600)) (.node 81399798480 (.leaf 81244603440) (.leaf 81510652080))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 82537895440 (.node 82006470000 (.node 81865383600 (.node 81776700720 (.leaf 81710188560) .empty) (.leaf 81942981120)) (.node 82292169960 (.leaf 82175773680) (.leaf 82408566240))) (.node 82796553840 (.node 82739376720 (.leaf 82677173040) (.leaf 82768336560)) (.node 83007175680 (.leaf 82874151360) (.leaf 83140200000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 81655413840 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 79509240720 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 75548032560 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 84503699280 (.node 83630727180 (.node 83490366960 (.node 83286015120 (.leaf 83273224320) .empty) (.leaf 83572529040)) (.node 83894857200 (.leaf 83831187440) (.leaf 84167443360))) (.node 85035796560 (.node 84914509680 (.node 84769747920 (.leaf 84658894320) .empty) (.leaf 84969284400)) (.node 85202076960 (.leaf 85124479440) (.leaf 85265565840))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 86443637280 (.node 86055649680 (.node 85796991280 (.node 85667662080 (.leaf 85551265800) .empty) (.leaf 86027432400)) (.node 86266271520 (.leaf 86133247200) (.leaf 86399295840))) (.node 87090283280 (.node 86586580080 (.leaf 86545110960) (.leaf 86831624880)) (.node 87426539200 (.leaf 87153953040) (.leaf 87471804420))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 85279674480 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 88926757920 (.node 88461172800 (.node 88173605520 (.node 88028843760 (.leaf 87917990160) .empty) (.leaf 88228380240)) (.node 88538770320 (.leaf 88524661680) (.leaf 88810361640))) (.node 89392343040 (.node 89286528240 (.leaf 89056087120) (.leaf 89314745520)) (.node 89597748240 (.leaf 89525367360) (.leaf 89658391680))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 91177086000 (.node 90413048880 (.node 90090720720 (.node 89845675920 (.leaf 89804206800) .empty) (.leaf 90349379120)) (.node 90730900260 (.leaf 90685635040) (.leaf 91021890960))) (.node 91668536960 (.node 91432701360 (.leaf 91287939600) (.leaf 91487476080)) (.node 91783757520 (.leaf 91720268640) (.leaf 91797866160))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 89702733120 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 87762795120 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 92961828960 (.node 92651438880 (.node 92545624080 (.node 92315182960 (.leaf 92185853760) .empty) (.leaf 92573841360)) (.node 92856844080 (.leaf 92784463200) (.leaf 92917487520))) (.node 93692879280 (.node 93349816560 (.leaf 93063302640) (.leaf 93672144720)) (.node 94280986800 (.leaf 93989996100) (.leaf 94436181840))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 95910534720 (.node 95328553320 (.node 95042853360 (.node 94927632800 (.leaf 94746571920) .empty) (.leaf 95056962000)) (.node 95574278800 (.leaf 95444949600) (.leaf 95677742160))) (.node 96608912400 (.node 96115939920 (.leaf 96043559040) (.leaf 96220924800)) (.node 96951975120 (.leaf 96931240560) (.leaf 97249091940))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 94547035440 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 99169630560 (.node 98316057840 (.node 98186728640 (.node 97806131280 (.leaf 97695277680) .empty) (.leaf 98301949200)) (.node 98704045440 (.leaf 98587649160) (.leaf 98833374640))) (.node 99505886480 (.node 99375035760 (.leaf 99302654880) (.leaf 99480020640)) (.node 99751611960 (.leaf 99635215680) (.leaf 99868008240))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 101561045040 (.node 100799178480 (.node 100533129840 (.node 100508187780 (.leaf 100190336400) .empty) (.leaf 100643983440)) (.node 101065227120 (.leaf 100954373520) (.leaf 101408020560))) (.node 102092470480 (.node 101846745000 (.leaf 101575153680) (.leaf 101963141280)) (.node 102295702080 (.leaf 102118336320) (.leaf 102428726400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 100037311920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 97540082640 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 92069457480 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 83184541440 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32908402800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 58 7 31260715200) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (58 * maximumGapScale : ℕ) 21
      (7 * (maximumGapScale / 10) : ℕ) 25274620800 =
      [0, 1862340480, 2128389120, 7848434880, 11672884080, 13269175920, 44529891120, 44529891120, 45594085680, 57865579200, 59727919680, 64350514800, 64882612080, 71134755120, 77952251520, 97240777920, 98571021120, 102927567600, 108115516080, 123579593280, 124377739200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 58 7 25274620800 = 31260715200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 58 7 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 58 7 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 58 7 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 58 7 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 58 7 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 58 7 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 58 7 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 58 7 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 58 7 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 58 7 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 58 7 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 58 7 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 58 7 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 58 7 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 58 7 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 58 7 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 58 7 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 58 7 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 58 7 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 58 7 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 58 7 20 phases = true := by
  decide +kernel

theorem exactSample_58_7 :
    ramseyMaxGap ((58 : ℕ) : ℝ) 21 (((7 : ℕ) : ℝ)/10) =
      ((31260715200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 58 7 (by decide) 31260715200 25274620800 phases ?_ phasesBound witnessGap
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
