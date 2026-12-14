import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 441080640 (.node 322328160 (.node 211629600 (.leaf 199536480) .empty) (.leaf 399072960)) (.node 517316800 (.leaf 465585120) (.leaf 712071360))) (.node 1319157840 (.node 1189828640 (.node 1146055680 (.leaf 1047566520) .empty) (.leaf 1251260010)) (.node 1360941120 (.leaf 1330243200) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2073970080 (.node 1696060080 (.node 1629547920 (.node 1551950400 (.leaf 1454953500) .empty) (.leaf 1693036800)) (.node 1862340480 (.leaf 1707145440) (.leaf 2061876960))) (.node 2379657280 (.node 2261413440 (.leaf 2184668640) (.leaf 2327925600)) (.node 2574411840 (.leaf 2502520020) (.leaf 2638315680))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1448487040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3440156720 (.node 3259095840 (.node 3192583680 (.node 3181498320 (.leaf 3112068960) .empty) (.leaf 3223281600)) (.node 3317293980 (.leaf 3310827520) (.leaf 3414290880))) (.node 3569485920 (.node 3555377280 (.leaf 3491888400) (.leaf 3558400560)) (.node 3916392480 (.leaf 3724680960) (.leaf 3924217440))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4772247480 (.node 4364860500 (.node 4190266080 (.node 4123753920 (.leaf 4047009120) .empty) (.leaf 4317243840)) (.node 4500656160 (.leaf 4436752320) (.leaf 4568553990))) (.node 5085622080 (.node 5043838800 (.leaf 4974409440) (.leaf 5054924160)) (.node 5173168000 (.leaf 5121436320) (.leaf 5276631360))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3936310560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2909907000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5909349600 (.node 5587021440 (.node 5420741040 (.node 5417717760 (.leaf 5354228880) .empty) (.leaf 5431826400)) (.node 5786557920 (.leaf 5778732960) (.leaf 5798651040))) (.node 6227200980 (.node 6179584320 (.node 6052606560 (.leaf 5986094400) .empty) (.leaf 6185630880)) (.node 6430894470 (.leaf 6362996640) (.leaf 6518191680))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 7216569360 (.node 6983776800 (.node 6917264640 (.node 6906179280 (.leaf 6634587960) .empty) (.leaf 6947962560)) (.node 7138971840 (.leaf 7035508480) (.leaf 7164837680))) (.node 7645397760 (.node 7449361920 (.leaf 7294166880) (.leaf 7641073440)) (.node 7682154480 (.leaf 7660991520) (.leaf 7771690080))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6551447760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8413788240 (.node 8089541460 (.node 8041924800 (.node 7986575520 (.leaf 7914947040) .empty) (.leaf 8047971360)) (.node 8293234950 (.leaf 8225337120) (.leaf 8380532160))) (.node 8810303040 (.node 8768519760 (.leaf 8496928440) (.leaf 8779605120)) (.node 8897848960 (.leaf 8846117280) (.leaf 8983054080))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9710775360 (.node 9503413920 (.node 9311702400 (.node 9156507360 (.leaf 9078909840) .empty) (.leaf 9415165760)) (.node 9523332000 (.leaf 9507738240) (.leaf 9544494960))) (.node 9910311840 (.node 9848916000 (.leaf 9816086280) (.leaf 9904265280)) (.node 10087677600 (.leaf 9951881940) (.leaf 10155575430))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 9001312320 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7848434880 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 5302497200 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11018847840 (.node 10708457760 (.node 10641945600 (.node 10359268920 (.leaf 10276128720) .empty) (.leaf 10672643520)) (.node 10845394560 (.leaf 10760189440) (.leaf 10941250320))) (.node 11523231720 (.node 11385672480 (.node 11277506240 (.leaf 11174042880) .empty) (.leaf 11406835440)) (.node 11678426760 (.leaf 11573115840) (.leaf 11711256480))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 12221609400 (.node 12105213120 (.node 11950018080 (.node 11814222420 (.leaf 11772652320) .empty) (.leaf 12017915910)) (.node 12147539040 (.leaf 12138469200) (.leaf 12178726560))) (.node 12703822560 (.node 12534984000 (.leaf 12504286080) (.leaf 12570798240)) (.node 12803590800 (.leaf 12707735040) (.leaf 12881188320))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11766605760 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 13676562900 (.node 13540767240 (.node 13248012960 (.node 13139846720 (.leaf 13036383360) .empty) (.leaf 13269175920)) (.node 13628946240 (.leaf 13573596960) (.leaf 13634992800))) (.node 14009879520 (.node 13967553600 (.leaf 13812358560) (.leaf 14000809680)) (.node 14049715680 (.leaf 14041067040) (.leaf 14083949880))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 15002187200 (.node 14665931280 (.node 14570075520 (.node 14566163040 (.leaf 14397324480) .empty) (.leaf 14612209920)) (.node 14872858000 (.leaf 14743528800) (.leaf 14898723840))) (.node 15435937440 (.node 15335209890 (.leaf 15131516400) (.leaf 15403107720)) (.node 15497333280 (.leaf 15491286720) (.leaf 15538903380))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 14366626560 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 13010517520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 16528271760 (.node 15946290360 (.node 15872220000 (.node 15863150160 (.leaf 15829894080) .empty) (.leaf 15912056160)) (.node 16428503520 (.leaf 16228967040) (.leaf 16474550400))) (.node 16761064320 (.node 16712055360 (.leaf 16605869280) (.leaf 16735198480)) (.node 16916259360 (.leaf 16864527680) (.leaf 16993856880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 17734560480 (.node 17401243860 (.node 17353627200 (.node 17298277920 (.leaf 17265448200) .empty) (.leaf 17359673760)) (.node 17692234560 (.leaf 17537039520) (.leaf 17725490640))) (.node 18091307520 (.node 17795697920 (.leaf 17774396640) (.leaf 17808630840)) (.node 18336890880 (.leaf 18290844000) (.leaf 18468209760))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 17197550370 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 19116377280 (.node 18856197360 (.node 18726868160 (.node 18623404800 (.leaf 18574395840) .empty) (.leaf 18778599840)) (.node 19059890850 (.leaf 18985526560) (.leaf 19088989920))) (.node 19222014240 (.node 19160618400 (.leaf 19127788680) (.leaf 19215967680)) (.node 19399380000 (.leaf 19263584340) (.leaf 19554575040))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 20485745280 (.node 20153184480 (.node 19977834240 (.node 19658038400 (.leaf 19636737120) .empty) (.leaf 20136556440)) (.node 20330550240 (.leaf 20199231360) (.leaf 20352720960))) (.node 20847867040 (.node 20640940320 (.leaf 20589208640) (.leaf 20718537840)) (.node 20951330400 (.leaf 20922231330) (.leaf 20978717760))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 19596900960 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 18490380480 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 15674699040 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10242872640 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 21459241440 (.node 21237844320 (.node 21084354720 (.node 21078308160 (.leaf 21022958880) .empty) (.leaf 21125924820)) (.node 21261720480 (.leaf 21245384160) (.leaf 21416915520))) (.node 22192890720 (.node 22015524960 (.node 21840174720 (.leaf 21520378880) .empty) (.leaf 22061571840)) (.node 22348085760 (.leaf 22215061440) (.leaf 22451549120))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 22968865920 (.node 22813670880 (.node 22710207520 (.node 22658475840 (.leaf 22580878320) .empty) (.leaf 22784571810)) (.node 22852469640 (.leaf 22841058240) (.leaf 22946695200))) (.node 23124060960 (.node 23100184800 (.leaf 22988265300) (.leaf 23107724640)) (.node 23321581920 (.leaf 23279256000) (.leaf 23702515200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 22503280800 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 24313889600 (.node 24077401920 (.node 24035831820 (.node 23923912320 (.leaf 23877865440) .empty) (.leaf 24055231200)) (.node 24183038880 (.leaf 24171627480) (.leaf 24210426240))) (.node 49052718000 (.node 24443218800 (.leaf 24365621280) (.leaf 49041632640)) (.node 49119230160 (.leaf 49055741280) (.leaf 49196827680))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 49602722400 (.node 49497518070 (.node 49418534880 (.node 49352022720 (.leaf 49300291040) .empty) (.leaf 49429620240)) (.node 49558949440 (.leaf 49516346880) (.leaf 49584815280))) (.node 49972802880 (.node 49701211560 (.leaf 49618071360) (.leaf 49817607840)) (.node 50231461280 (.leaf 50036706720) (.leaf 50283192960))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 49293824580 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 23744841120 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 51156165060 (.node 50903973120 (.node 50549241600 (.node 50537148480 (.leaf 50426449920) .empty) (.leaf 50748778080)) (.node 50918081760 (.leaf 50915058480) (.leaf 50981570640))) (.node 51299015040 (.node 51280875360 (.node 51214363200 (.leaf 51162631520) .empty) (.leaf 51291960720)) (.node 51369558240 (.leaf 51359858550) (.leaf 51378687360))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 52399488960 (.node 51679948320 (.node 51480411840 (.node 51465062880 (.leaf 51447155760) .empty) (.leaf 51563552040)) (.node 52145533440 (.leaf 51835143360) (.leaf 52288790400))) (.node 52777398960 (.node 52611118560 (.leaf 52411582080) (.leaf 52766313600)) (.node 52882709880 (.leaf 52780422240) (.leaf 52978685760))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 51421289920 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 53283630400 (.node 53161355520 (.node 53143215840 (.node 53076703680 (.leaf 53024972000) .empty) (.leaf 53154301200)) (.node 53231898720 (.leaf 53222199030) (.leaf 53241027840))) (.node 53425892520 (.node 53327403360 (.leaf 53309496240) (.leaf 53342752320)) (.node 54007873920 (.leaf 53542288800) (.leaf 54151130880))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 54841026240 (.node 54628654080 (.node 54583008480 (.node 54473459040 (.leaf 54366016320) .empty) (.leaf 54589855320)) (.node 54642762720 (.leaf 54639739440) (.leaf 54745050360))) (.node 55005556320 (.node 54887312480 (.leaf 54880846020) (.leaf 54939044160)) (.node 55023696000 (.leaf 55016641680) (.leaf 55084539510))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 54273922560 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 53018505540 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 50307697440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 55870214400 (.node 55205092800 (.node 55171836720 (.node 55145970880 (.leaf 55103368320) .empty) (.leaf 55189743840)) (.node 55404629280 (.leaf 55288233000) (.leaf 55770446160))) (.node 56445348960 (.node 56228356800 (.node 56136263040 (.leaf 56077141120) .empty) (.leaf 56335799520)) (.node 56607390840 (.leaf 56505103200) (.leaf 56743186500))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 57111774720 (.node 57008311360 (.node 56886036480 (.node 56878982160 (.leaf 56801384640) .empty) (.leaf 56956579680)) (.node 57052084320 (.leaf 57034177200) (.leaf 57067433280))) (.node 57632786640 (.node 57266969760 (.leaf 57150573480) (.leaf 57512014560)) (.node 57939481600 (.leaf 57732554880) (.leaf 57998603520))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 56749652960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58741322640 (.node 58469731320 (.node 58367443680 (.node 58307689440 (.leaf 58198140000) .empty) (.leaf 58401833490)) (.node 58611993440 (.leaf 58605526980) (.leaf 58663725120))) (.node 58896517680 (.node 58818920160 (.leaf 58748376960) (.leaf 58870651840)) (.node 58929773760 (.leaf 58914424800) (.leaf 58974115200))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60060480480 (.node 59649670080 (.node 59495127120 (.node 59374355040 (.leaf 59129310240) .empty) (.leaf 59594895360)) (.node 59860944000 (.leaf 59801822080) (.leaf 59953037760))) (.node 60332071800 (.node 60229784160 (.leaf 60170029920) (.leaf 60264173970)) (.node 60526065600 (.leaf 60467867460) (.leaf 60603663120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59012913960 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 58090697280 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 60991650720 (.node 60792114240 (.node 60758858160 (.node 60732992320 (.leaf 60681260640) .empty) (.leaf 60776765280)) (.node 60862321520 (.leaf 60836455680) (.leaf 60875254440))) (.node 61815378240 (.node 61512010560 (.leaf 61357467600) (.leaf 61723284480)) (.node 62045343360 (.leaf 61922820960) (.leaf 62126514450))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 62853991200 (.node 62595332800 (.node 62466003600 (.node 62388406080 (.leaf 62330207940) .empty) (.leaf 62473057920)) (.node 62698796160 (.leaf 62621198640) (.leaf 62724662000))) (.node 63585624960 (.node 63219808080 (.leaf 63203180040) (.leaf 63374351040)) (.node 63785161440 (.leaf 63677718720) (.leaf 63907683840))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62194412280 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 64587002480 (.node 64335398400 (.node 64250746560 (.node 64192548420 (.leaf 64056752760) .empty) (.leaf 64328344080)) (.node 64483539120 (.leaf 64457673280) (.leaf 64561136640))) (.node 65447965440 (.node 65082148560 (.leaf 64716331680) (.leaf 65236691520)) (.node 65647501920 (.leaf 65540059200) (.leaf 65851195410))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66837330560 (.node 66345879600 (.node 66197738880 (.node 66190684560 (.leaf 66054888900) .empty) (.leaf 66320013760)) (.node 66578672160 (.leaf 66423477120) (.leaf 66811464720))) (.node 67238251080 (.node 66959605440 (.leaf 66944489040) (.leaf 67102455420)) (.node 67402399680 (.leaf 67310305920) (.leaf 67509842400))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65919093240 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63988854930 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60610717440 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 55094239200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 20990129160 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 4 19787367600) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 24443218800 =
      [0, 0, 3259095840, 3259095840, 4423058640, 4423058640, 6983776800, 26771144400, 26771144400, 33522128640, 33522128640, 41669868240, 41669868240, 49119230160, 49119230160, 59594895360, 59594895360, 60758858160, 60758858160, 78218300160, 78218300160] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 4 24443218800 = 19787367600 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 4 20 phases = true := by
  decide +kernel

theorem exactSample_37_4 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((19787367600 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 4 (by decide) 19787367600 24443218800 phases ?_ phasesBound witnessGap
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
