# Verification summary (release copy)

| Check | Result |
|---|---|
| Forbidden tokens in the 167 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 167/167 |
| Compiler output (errors or warnings) of the 163 library modules | none |
| `#print axioms` lines of `AxPaperVII` within `[propext, Classical.choice, Quot.sound]` | 242/242 |
| `#print axioms` lines of `AxPaperVII3` (new in version 3) within the same set | 21/21 |
| `#print axioms` lines of the vendored `AxPaperVI` within the same set | 171/171 |
| `#print axioms` lines of the vendored `PaperIIIAxioms` within the same set | 161/161 |
| Lean files whose SHA-256 equals the hash recorded by the build | 167/167 |
| Lean files of version 2 of this record, unchanged | 159/159 |
| `lean/PaperVI/NoNamedInput.lean` byte-identical to the file of the same path in the PaperVI Lean record version 2 | 1/1 |
| New Lean files (`LogPlusDefs`, `Excl`, `LogPlusTable`, `LogPlusOne`, `Statements3`, `LogPlusField`, `AxPaperVII3`) | 7 |

## Lean sources (36283 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/AxiomsCheck/PaperIIIAxioms.lean` | 163 | `56616c3587765daed9dc233753d7b8636941ffe31a5c46bb3ed590cdf15e5025` |
| `lean/Bridge/Encode.lean` | 254 | `2d41010ead9afe5ff01eb3c61c449e4bc2dcf5f8446e741c4c076bd9a701e8cb` |
| `lean/Bridge/Iface.lean` | 31 | `f7c546c2747b4e76bb64adf2be0ea1baaaf2531bb44eba66e515d83b9e6cd8ec` |
| `lean/Bridge/Main.lean` | 64 | `94b80f20bd18a18a694d4248e447e50938e591074dd234b0e03abd3566c487fd` |
| `lean/Bridge/Mmax.lean` | 158 | `1b35e006537a56d8fd43a03db0aa63e9c05a03d78d4e5cad4b5e02bc3563aa9d` |
| `lean/MLNC/Alt3Syz.lean` | 153 | `7916940ab6a78dea43d7bdde5894d28fe07d044c4a39516f607cfc0a4b567b69` |
| `lean/MLNC/Blowup.lean` | 175 | `5fc30bc7e5efb583776075d7cb9414ce7e2cd849ced15a91ce30cdd16bd16016` |
| `lean/MLNC/CrOne.lean` | 196 | `df868c0f7c3317291f061e137880bc381c528a3bb35ab958e362d940f2d9db4c` |
| `lean/MLNC/CrOneAux.lean` | 312 | `77506545c60e05301a82d692db4d2ffd047db54403720b4bfc9c55261b51e461` |
| `lean/MLNC/Dim3Exact.lean` | 340 | `a4fba6f6efee234caebbedd1284144772faad91f6eda4ea2e11528d23f340fb0` |
| `lean/MLNC/FieldInv.lean` | 139 | `d36787b1bfb4b1298ffbf69f526f74c15b050ccf72d854aff04ed9eeda6596b1` |
| `lean/MLNC/FieldInvA.lean` | 241 | `43bf60370adfff82f5014dd8448af234d909b93602d385642bb43f47754b5790` |
| `lean/MLNC/FieldInvB.lean` | 134 | `c7b98c8d982eba39de5791717936db60eee413fc21ab6718e00e97428e223a91` |
| `lean/MLNC/HigherId.lean` | 210 | `e56c0795d4d5ff9bb4c2083f02f16975a08f431c2416c470e29aed2b449a87dd` |
| `lean/MLNC/HigherId2.lean` | 262 | `260696efa0fceb7631052a2f15bc0555fb9022c81b941c7c57e40e393fb42563` |
| `lean/MLNC/Kron.lean` | 112 | `fb6ea32014ca175a93e69c6ba7d915465f8de05378fd999175e9c5c58be6c433` |
| `lean/MLNC/Main.lean` | 54 | `17d2a01fdf987e6e942d65b4e5444d3c8f3390a990cca1c6a86f1ce1ad9b1b85` |
| `lean/MLNC/Popcount.lean` | 278 | `5957a06cedea1c56fe113e8b65495b5d254856121ae969487d65217046525ff2` |
| `lean/MLNC/PopcountF.lean` | 100 | `cf81994640d750b818f4377c3e1b7cf28bc975035482154384d9b6ec21e31241` |
| `lean/MLNC/PrAccount.lean` | 624 | `79970bef20ae6dc5444e9fcd14ef0a1e916464bd1159e46e35f64c0531bc4239` |
| `lean/MLNC/PrCons.lean` | 359 | `89b4ca97c00f23bb1d4d6cb212fccd41ec4a4a24b211da05b05ca3e5d71b4030` |
| `lean/MLNC/PrConv.lean` | 198 | `9b8e41b6cbebb97697ec9f8b0218cbdcdf048bcb71056969ea3c475dc3d19835` |
| `lean/MLNC/PrConvAux.lean` | 184 | `271100a71fefcd6dd793827c9287540162c2141d1e14e5ce5a96cdcd4e63244e` |
| `lean/MLNC/PrIface.lean` | 154 | `905cae370c614ae873e32b7c8493660308ca57ebaa301eee5b32ebcfd2f6060c` |
| `lean/MLNC/PrPoly.lean` | 286 | `2042fd9168588b2c747cfe960e3c6628c0710ae3bf5a5b2db8d83dc567c875ea` |
| `lean/MLNC/PrPolyAux.lean` | 165 | `16bda09b135c98c3582b971f353e62536ccb12ff9737285ce672842eb5a636d5` |
| `lean/MLNC/PrReduce.lean` | 354 | `8f4d4e1af74a556c12e4b25de79e07f9d099360e6eebf860ad3431213ed7e542` |
| `lean/MLNC/PrShift.lean` | 191 | `ea7e9eef2934024694509f7d9cd67740617f948fe17218afecbe418daa6a2871` |
| `lean/MLNC/PrUbMain.lean` | 26 | `98104c6bcb5cc3b0af3f16b347a2e75029d949324e713350bf1c781a53f7bd10` |
| `lean/MLNC/Spec.lean` | 111 | `37b299501ba14f5a4815fb99d649da52924980c046be2b576d01957f1d4ce2fe` |
| `lean/MLNC/Spec2.lean` | 29 | `7551a58b38f00f071a4f93566c30e6491c0f8af2ef14000e9986b3931c445d99` |
| `lean/MLNC/Spec3.lean` | 30 | `fd37750760385939fa84aace84e906190f04d8c729221ce97b6159f0e75c9738` |
| `lean/MLNC/Spec4.lean` | 26 | `9aada61a17609777df4b67f04cba9a2207bfdadd58579a44244b89c7960785bf` |
| `lean/MLNC/Spec5.lean` | 21 | `60d7bad822513aba42df1873b51c2d235533a64b0a0810ac4334e45e6d0354ed` |
| `lean/MLNC/Spec6.lean` | 29 | `6ec2bf835093b17dc0e510faf52e43b80fa9be3deacea340007d36a721ad2659` |
| `lean/MLNC/Spec7.lean` | 33 | `c63df07058b292ed1e46bf2b95edbd273a7ab58157aa705288f21b4f48fffbd6` |
| `lean/MLNC/Spec8.lean` | 25 | `2f1f47922eea7f151c28596db80b3211f3ffae26d148f056a2bb9824989f0bd3` |
| `lean/MLNC/Spec9.lean` | 48 | `177dcc213f996ded4815d749222d8b13f23bdce30d1bdbdb6a350cefc0230895` |
| `lean/MLNC/TightRanks.lean` | 147 | `926613f2807b2a46acae9b3e04351ea0ef8f1912eeda542a8d186191c4de5d14` |
| `lean/MLNC/TightSup.lean` | 172 | `9da3928a4480ec4d677e3797d579f79e65cdf1453a8afcbad271758caaff7aac` |
| `lean/MLNC/Toeplitz.lean` | 479 | `16be30d4b1783367f913d0bbf5a72987b6a2c0a8e11dc2e91d8cd83e577cc919` |
| `lean/MLNC/Wedge.lean` | 237 | `a7b7b9c2b887953b2da66f4628c1bffbcf585b0ab4fe5b832eeaa0d6810bbbf7` |
| `lean/PaperIII/Alt3.lean` | 180 | `f976e4186782670cb46e60cdcad23237c1064ffaf79a4ca94f25125948892583` |
| `lean/PaperIII/Alt3Class.lean` | 689 | `e295d53ebdd0685b7d0bd7641c770e276f568903200e776c2cb617736a35e93c` |
| `lean/PaperIII/AnyField.lean` | 412 | `8610915405da559e4bd4f0cccd9e2f6cd33ede933d927cc010c28d3dc5559c06` |
| `lean/PaperIII/Blocks.lean` | 213 | `41e91a0dcbb336e1ae0a192c4d920fd03d1b03f19a5b28d90b0b2fb34f1eeb0b` |
| `lean/PaperIII/CompBlocks.lean` | 190 | `9267f623422dd419d8cc3a67ac41e398ba7092f82292bd4808246a6b1629c71a` |
| `lean/PaperIII/Defs.lean` | 49 | `0d9144651a2783e7a067be2235bdd857db417531d61ddbc1ac160976c78d08a6` |
| `lean/PaperIII/DeltaM.lean` | 246 | `74303946f239fb3fde2210428498ebd4bd3668ca8cfdbdc2e0a444a0a55647bf` |
| `lean/PaperIII/DeltaMTwo.lean` | 418 | `fd36c8828e06918b0ed400ec1bd8593219e1cb5ead91ec4289c4c6eb38a77285` |
| `lean/PaperIII/DimBounds.lean` | 315 | `f4d9f591bbdcf1b695a9a6bfe77d41417b00118d3bdada41c2e36e5ef2e5f9a2` |
| `lean/PaperIII/ExactTable.lean` | 38 | `690d92a92d9e3997b40f51dd462b6e6f8191247495d5187624b7df87a2eefcb8` |
| `lean/PaperIII/FinalForms.lean` | 95 | `02e2fbb586454cbbd9a4770f4e82b58a0fd212d9c68b8f8593cc0bb0b2ef0fd3` |
| `lean/PaperIII/Generic.lean` | 174 | `5adac15eeca726ccc1f83e5e079a8ac514ca0507383154bcbcdfdf21b6d6001f` |
| `lean/PaperIII/H12.lean` | 225 | `17c0ef248689f4cf10968da85bf6da64e77b42080c5f5e1b0edabb1fb85d60cf` |
| `lean/PaperIII/HigherId.lean` | 221 | `2c2c69607ade163cc0ca53b1dae6f7e0c1a5715e5b9226e7772815b1ae100626` |
| `lean/PaperIII/ILog.lean` | 138 | `90bbfac894328fdae894bacda1c312e2fba1fa36875b72edf5328ecd302bbad4` |
| `lean/PaperIII/Lemma34.lean` | 358 | `fd0dceeef986ba71b582351a04e5b4572fab7289a3a886352bc0d32b436c6a53` |
| `lean/PaperIII/Lemma41.lean` | 77 | `0eacff814159928c3f4e0f7f984e7da90d43e25e97e806aab6a30636dcbc9e4b` |
| `lean/PaperIII/Lemma41Three.lean` | 400 | `37f393629e5fb84c526369d515872bcfaa6134a956b25be34839a13f66ae24cc` |
| `lean/PaperIII/Lemma41Two.lean` | 363 | `6574738d55452394accda114eeb75df9b6f76ac5619dfddf92daa6a4b7d67d6a` |
| `lean/PaperIII/Lemma42.lean` | 378 | `6097c069a8e8f5ebbccbfed54f75fd6cefd13eb74a9cac8b75165bfa882bdf31` |
| `lean/PaperIII/LinSpace.lean` | 299 | `fbb35bddcf2573bd817138ea6b04ed053f016e21d5d7c94459a746fc333c340f` |
| `lean/PaperIII/LogGap.lean` | 125 | `899da70993206c17b5e93ea5eb28f90639ad148364631b1093d4c102c2c5f9a8` |
| `lean/PaperIII/MFour.lean` | 183 | `f7056415830ea6ed0bc7a902460f3e0abea9db98bda0caf6eef0cd6afc014575` |
| `lean/PaperIII/Main.lean` | 212 | `36948e2116c7235ef93ada979d75db830bb661919841788696e00765b8e9187f` |
| `lean/PaperIII/NormalForm.lean` | 166 | `3e93da11bb4b15f711c2b8064adbf7abce0f0c03b2e6bc27c37c803abe4337d1` |
| `lean/PaperIII/Prop33.lean` | 720 | `d8a195d7f41cce7068d3c3a8611a2b7f3f546cdb10c054468e39ea3103ee23bd` |
| `lean/PaperIII/Prop35.lean` | 576 | `474d26bb778ecbf2a8ad31f8b70a8044f70c00c5f89f9cc9ec446da76c239466` |
| `lean/PaperIII/Prop35Eight.lean` | 477 | `cd1994b45183d8ccb7d6f1f6cf25d982826c930e9782c040d6b2e6b74a5d14ca` |
| `lean/PaperIII/SliceRank.lean` | 245 | `1bbed927e8918ce1907a3358b228c54044f868f07d4572466e6037fc0c546f53` |
| `lean/PaperIII/SuperLogSpaces.lean` | 142 | `15ad5a6f26d15e17d9919b0c7e59ed56f090952f96e3f5f612574e7469a5b900` |
| `lean/PaperIII/TableLowerA.lean` | 452 | `b553f2231159c5ae2d4d31d777301e0468a9029a7228702ca2913e0cff82d8e8` |
| `lean/PaperIII/TableLowerB.lean` | 499 | `0b44e6bea7559cd81214d5abd3abe0bd16ec4baca1f4568bd46e0d8543faaeb1` |
| `lean/PaperIII/TableLowerC.lean` | 445 | `bac13b985d48c0a737425b7a0171797babe88e9734da631cdc6939996606e775` |
| `lean/PaperIII/Thm12One.lean` | 97 | `5d1117e67626269696aa479e2a66000d1c9d1df35a3acb36d9df6aa9297035b3` |
| `lean/PaperIII/Thm12Three.lean` | 418 | `716a16af583cb5bf803ce5174ea8bc708d943d15e7a0e062f40e4ffd41296a8c` |
| `lean/PaperIII/Thm12Two.lean` | 128 | `085dd127368d875a5cc8878b8bcf248e77875bc5caa1482d252573a33353910a` |
| `lean/PaperIII/TowerBounds.lean` | 247 | `a16d735e4ac151837ab5c8854e8abdc9e65c5d242dfe1c227115dd2ddffa5207` |
| `lean/PaperIII/Transpose.lean` | 154 | `d28df496d903687c6c4a7b6124ad7a7d751ff93ac6c372a2292885f2dd25b446` |
| `lean/PaperIV/Cdq.lean` | 217 | `e9434abf7b15cb0ee9d132faa278f3e9d90db10493cbf86f64652f539d9e6ec4` |
| `lean/PaperIV/H12.lean` | 290 | `20e972df7f2a8eb9003692529170c6f752e34ef6d8b6b98b9beb3d9a67ab53dc` |
| `lean/PaperIV/M9.lean` | 107 | `c94de6052c46df4b3ada6eecb435690a2490ee34fbe56c54e7252207543e2318` |
| `lean/PaperIV/MultilinDefs.lean` | 313 | `06249c4aa231da33a1b016a77826409fecc43136709ad4cc56bbcfdc2f3872db` |
| `lean/PaperIV/Nonvanish.lean` | 149 | `152947fa164a311cfbd65632a8915b6af35e87667ef98d261baffb51de8aa6a6` |
| `lean/PaperIV/RankMinor.lean` | 136 | `9bd96902784af5f1943aa65b639e179c0c5741698793b2d83aa76f45a53dd623` |
| `lean/PaperIV/Rig4A.lean` | 121 | `df0ea65e4e7103bd71271e20eb63de1d92ad5a2b6a17d1925fc74064f1767ee9` |
| `lean/PaperIV/Rig4B.lean` | 133 | `c575d5d0435aa93bbd85e0a98ce5c42afc5ef4aa01550802f7fd4ad78f92a1dc` |
| `lean/PaperIV/Rig4C.lean` | 231 | `a1333be52a3084250b3f126b9d3c800f7b6c404c7c03c98ff2146e270da868d0` |
| `lean/PaperIV/Rig4D.lean` | 319 | `6b68417470f9520b7f2ed85984ac9dc0066b1320a50f5b132eb44df6bae5d1bc` |
| `lean/PaperIV/Rig4Dual.lean` | 152 | `166224bb6c5be4f088363f22186a476e1a38ca5cb986be244c325470ba39be73` |
| `lean/PaperIV/Rig4E.lean` | 145 | `65e8f6d510f2f161ff0cbb128273aeff6f9dce6e430645b3a83cb74bb1f02fdf` |
| `lean/PaperIV/Rig4F.lean` | 229 | `73b1dfb62259d7156a5587d115853256e976a02502500844a5ebfc72f688e4a7` |
| `lean/PaperIV/Rig4Final.lean` | 87 | `a223da9a886903022ac3fa9fa84eca6290537f5a17d74a6b8bbcdf152af07abe` |
| `lean/PaperIV/Rig4Gen.lean` | 140 | `006f410f85bc27e8a3bb904bb0bd85a1e00ed0abfb07ad80d4a0e49e18f74f8e` |
| `lean/PaperIV/Rig4Infra.lean` | 86 | `46a702dc87f91b30977e1b266a52a3b969cbd751f33ea11d5d9b0f652c42c321` |
| `lean/PaperIV/Rig4Lin.lean` | 59 | `c7ff9e9f7a5e6b15695a3239510be7d576f190359fd9045b4ba5fd7507a44801` |
| `lean/PaperIV/Rig4M9.lean` | 144 | `9b46a7aa6ac3f7e4395b9bd45304ac44a97d38b23a3319956eff4b3018e9c801` |
| `lean/PaperIV/Rig4M9a.lean` | 151 | `90089be802afec832c7b68dc24d5b64842ea8ac8d3ad2396282c43d5d05842b1` |
| `lean/PaperIV/Rig4RPQ.lean` | 106 | `f21fd75a7aeef5da9a7d4cdaf8b27c467daebe51544b1960f03ee040c6d91890` |
| `lean/PaperIV/Table2.lean` | 229 | `6293f9437f230285aca9be7c48fc4512e286309501e5c111fe246f1c46eaaad8` |
| `lean/PaperIV/Thm13PR.lean` | 134 | `366f1b1cad14c3a702281b99cc9628c6e7ea9f27dfd62689a38839eedbe4553d` |
| `lean/PaperIV/Thm13Part1.lean` | 229 | `7583a7135e339f22e461bf0364a2b2861143f8605c1081f2c4a1f6eb507baaad` |
| `lean/PaperIV/Thm13Part2.lean` | 346 | `fcc8fa06bc3a2f883bdc129e76f0f6b9820c2e74ee6ae1a2dfbc7d5e04f353c4` |
| `lean/PaperVI/CompIneq.lean` | 364 | `213e39c0a5e59e1b46d52f9b31292bb4254e701736a5fa2c40013ba4be87f719` |
| `lean/PaperVI/Core9.lean` | 214 | `9e58c18ef73dd31816ae4b0ba04e051930fa1719200e96f95c50835fc2a1a8c7` |
| `lean/PaperVI/Exact1213.lean` | 87 | `cf83ee5f2c5186fbf9d7db5b697214b5b70ac705d548fe057591c92604c0551e` |
| `lean/PaperVI/GenCases.lean` | 421 | `e85b5e24126a0eea916b44aeac600d5f9f2195aff12beb6ec45367208c0f6598` |
| `lean/PaperVI/H13.lean` | 174 | `cc1270c2665d05e37c7111e561ef000ea86b15459600c886c7077c313aba1584` |
| `lean/PaperVI/H17.lean` | 193 | `91261a1652b555e0111702ae863c32c926cca74441f3e4b4358ceea52a93912a` |
| `lean/PaperVI/InstCert.lean` | 130 | `955a63f112cdc1373a6ba554d72583f7468b2c3ddcac54a813866bd60843ecd1` |
| `lean/PaperVI/Instanton.lean` | 307 | `e1842c3af7d91f4dbe0832136e7e37cb9510e77fc257b2d28180cd777b242828` |
| `lean/PaperVI/Lower.lean` | 365 | `2dcce209967432018d3dfa0ae50fd46e2f9db33ebe5c9224d966ef0d468e7969` |
| `lean/PaperVI/M11QFacts.lean` | 377 | `36775fed79bb532baf00eda3a8a8df7a93542f06c60166c91aed672ba25ba290` |
| `lean/PaperVI/M11Upper.lean` | 284 | `fd1655530cc27ae4dfeeef103cb30a5308215fd7b0aa1e6b8bae145f653aaccc` |
| `lean/PaperVI/NoNamedInput.lean` | 167 | `f15086f8150d73a1937dc44e1530d45cf6888c788be7b9bfd5764412152f766d` |
| `lean/PaperVI/Reduction.lean` | 363 | `dc6ee9ebeaa5d0c7618ad7d73e9145e77718bbc122830e2d5ffa1f3ecf073dd1` |
| `lean/PaperVI/Residual.lean` | 406 | `3739165fa480870cbd6151b1eb0b6633867c06c1cc46c7402aaa81619c60b5ea` |
| `lean/PaperVI/Seven.lean` | 499 | `3d9079603d069583551bcc102393d4763155e5fabadfbe605e417a4be68b4dfc` |
| `lean/PaperVI/Span.lean` | 404 | `ff36228712d9dc847b9fa528b714a3e320ba2c79dee1d58b73f980a9e41e8e47` |
| `lean/PaperVI/Statements.lean` | 92 | `d55ebc94def13fe7844e95c2fd0432ddffd13a0387faba7a5927048a665ae1b0` |
| `lean/PaperVICheck/AxPaperVI.lean` | 181 | `66a50d1faed12ee7a1686243de13ac92b43d6ae26d14a426a65fb9fe29873aa7` |
| `lean/PaperVII/Adapt.lean` | 111 | `66728678d67a6de1654303252aa15be23b59758634b195ed0076ffdb5af457b1` |
| `lean/PaperVII/EveryField.lean` | 111 | `840fccc8035ef6b451f1c4fcb3fee1cebef78266b97fa84861c958163fa8c42b` |
| `lean/PaperVII/Excl.lean` | 187 | `5a84ce89898e8c867cbc594f6518e7a3253832ac8f95631d14da2a16af66210c` |
| `lean/PaperVII/Final.lean` | 56 | `f57040aa35533a483be99492a6c05ed2e830f773cfe9de2612e7b6ae1203494d` |
| `lean/PaperVII/Laurent.lean` | 302 | `8b49ee5b0d62c8f52f262e6676f2b7c2f5fe2323bc3bc651d5ed14a8d5c4f443` |
| `lean/PaperVII/LogArith.lean` | 145 | `418657a7fbd0c15d4a8aa6727dbe4e5750dd6160450d63a3caaad1749c7f874c` |
| `lean/PaperVII/LogBound.lean` | 167 | `3d256f1a29fdae5544a87897a4a2da59028f4675daee3f79cab7f594d9a0c40c` |
| `lean/PaperVII/LogMain.lean` | 128 | `afb993c9967f20e2c4a9278316f01bb974be2389ba582c53a867f47694e12bf1` |
| `lean/PaperVII/LogPlusDefs.lean` | 124 | `3db8575f36b75049368de1f0c2d4bb0c13e6bd9b3510f1b50be265164dab1f27` |
| `lean/PaperVII/LogPlusField.lean` | 91 | `136c7762b93e6528c646e931bbebb39ac253c03fe0940be4c52b23fb6845e7c2` |
| `lean/PaperVII/LogPlusOne.lean` | 294 | `e853373732297f002255cb7cd3f4c155d6534eeee316e38480d22834ab053760` |
| `lean/PaperVII/LogPlusTable.lean` | 219 | `11a4bd35af7fec1f2ed8129def840afc7362260fd33d356365b7c6d55a9f298f` |
| `lean/PaperVII/MasterAbs.lean` | 283 | `d9ff191cecb7cb85ee2b8020f911d9ca033d4030854731477a8fd1ad391669f5` |
| `lean/PaperVII/MasterAbs1.lean` | 189 | `e6356343f3d370fb84dc77bdded389425b8a4b5d7c59bebc5953d2367be31c36` |
| `lean/PaperVII/MasterAux.lean` | 62 | `b7efbfd94b932710b6a9eacd5e38de23d3822987015b784ca1a8d59537f784fb` |
| `lean/PaperVII/MasterBlk.lean` | 117 | `9805156b18354e6180e8608e87d9731dfbbc09209890ae3992467b1789fecffc` |
| `lean/PaperVII/MasterPencil.lean` | 123 | `dccfac936e2bfd4aba51de97ef8b53288c1484660c500ed18ad0f909b391e7b6` |
| `lean/PaperVII/MasterPt.lean` | 298 | `97844543d36cdc7b7677521ed0ddda1f474b21a9a51d288d56bf0e423457b767` |
| `lean/PaperVII/MasterSchur.lean` | 332 | `686fa8d937d2cc2f0ed6bf301afa37a871bec2a01ec2919fee81adc4ebfe6b9e` |
| `lean/PaperVII/PRBound.lean` | 61 | `234347c04533fe77a1979d4b4a9bab0fd66f180918a1700f31ff0ac6df1ba5af` |
| `lean/PaperVII/PaperIIIBase.lean` | 56 | `9b777fc4f9358a98cf982936bceb840409ea16742f92ac5921bb9bb281e459e1` |
| `lean/PaperVII/PolyExplicit.lean` | 317 | `47bf6a89241e2fa19aedbbdf04fb099f8c1aeda679732c83a3e842677716407c` |
| `lean/PaperVII/PolyGeneral.lean` | 265 | `b695a4db30fab7ec79232938448d764bb9a477c10b7ea2540d846464cc60c49d` |
| `lean/PaperVII/PolyMain.lean` | 143 | `dc51fb21243d1f2b9309461b612755259e0ae6a7976a58cc5079e030353a3d8d` |
| `lean/PaperVII/PolyStep.lean` | 256 | `c9b128bebdabaed1fb02eaeb5875d0476f9608f9500715e8fcc4458657a99b0b` |
| `lean/PaperVII/SmallRanks.lean` | 337 | `f78626df4734c82aea7470994fa7b6fbe542fbc6f6867e80f0a2bc5b873ff62f` |
| `lean/PaperVII/Statements.lean` | 264 | `6089b305022fe3ebefb2081eb3d5a1f4d84c5a65a46d239165d3b15acc71ec19` |
| `lean/PaperVII/Statements3.lean` | 76 | `e3593d6b61a5b0e569d1f284a818203a853f61072c965bab41650e58cdccac01` |
| `lean/PaperVII/StatementsField.lean` | 77 | `2d582db5b4424538170c12137999915de38da37c8c10bdddad98169f3bfbca41` |
| `lean/PaperVII/Step1.lean` | 142 | `703621c7f9938ea77f245ab1b15f7598b2a307d45764e89a50798d039583dce1` |
| `lean/PaperVII/Step2.lean` | 193 | `d1cf163f797909330e6e6ec2bf2ded59341c59b296ed3d7da5d86c33e7cba941` |
| `lean/PaperVII/Thm12TwoPow.lean` | 345 | `1d0528d3ddcdd489b7541962e5bc4a6e5dcfcbddb4f4e895c1c7fde3dadce6d9` |
| `lean/PaperVII/Thm12TwoSmall.lean` | 310 | `88c5233274e80db6e19a4ac5a6a730ffc9cdc4af8e769b941fca6ed2b9f5043f` |
| `lean/PaperVIICheck/AxPaperVII.lean` | 302 | `8027089d07a90579dfbae256198578fe0648a9e1dcdd5e6f8e637ba1440ce018` |
| `lean/PaperVIICheck/AxPaperVII3.lean` | 32 | `5b2dd0d4fb46e3bff6e795ee5725bfab6542f999b505ffa325a23c1677841046` |
| `lean/TensorRanksII/NcrkBlock.lean` | 184 | `87a5b5180816724bcec91a93577bc9a2f32ab340a5f27dc9fa315d9ab7433c47` |
| `lean/TensorRanksII/NcrkDefs.lean` | 173 | `66aaa64770a9b6ec238332aacaf147a738fc2407478df6e17a7e330eea83c427` |
| `lean/TensorRanksII/NcrkG.lean` | 150 | `fe80de33badb5b8aee05637252f5e04c823953c05fd0fd7daea8267a285eae85` |
| `lean/TensorRanksII/NcrkGBound.lean` | 212 | `041679daa5dd6bd5d8269df493b9987b68337414868426b9d506efc2dd8b2694` |
| `lean/TensorRanksII/NcrkPopcount.lean` | 123 | `1efbe8f2cdaf4e0f8e0f1eeb156ae62bac8c87c43eca0d0492a48aa127ee7108` |
| `lean/TensorRanksII/NcrkRank2.lean` | 443 | `2493a99b0f702043d95562022d6650e32ab8e038a38a2bb69542c5e0d1e9eaa2` |
| `lean/TensorRanksII/NcrkRank2Prim.lean` | 442 | `f6a1c6424908b3466f39e5ce274b286192216cd1bb474e301ab8132fc49e5f32` |
| `lean/TensorRanksII/NcrkRank2Struct.lean` | 295 | `da2b795ebe617254a6faf383d38631fa098ae4b21d5958ba527ec14e47e21d0d` |
| `lean/TensorRanksII/NcrkRec.lean` | 196 | `a4f318c249ccbe3dc8c6c35d29ad48431a5e635a2210c7fd00c5aa931198a62f` |
| `lean/TensorRanksII/NcrkTransport.lean` | 201 | `09f9b1e6e2fafd8d28b50f0b77b49bd24c81785c7824f500880b198bc93e0f31` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `36ccf90b2664fdd1ddc50abc80160e87db539ee54b02bb3bf317c23607c71284` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| `lean/BUILD_ORDER.txt` | `8c3780591f3737364a55761f0c71b30904ec2fd2657704cfed5b9107cc03d823` |
