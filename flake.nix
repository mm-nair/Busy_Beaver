{
  description = "Collaborative Busy Beaver Research — Lean 4 Formalizations & Computational Testbed";

  inputs = {
    nixpkgs.url = "flake:nixpkgs";
  };

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      pythonEnv = pkgs.python3.withPackages (ps: with ps; [
        sympy
        z3-solver
        gmpy2
        numpy
      ]);
    in {
      devShells.${system}.default = pkgs.mkShell {
        packages = [
          pkgs.elan
          pythonEnv
          pkgs.z3
          pkgs.rustc
          pkgs.cargo
          pkgs.gcc
          pkgs.bubblewrap
          pkgs.jq
          pkgs.ripgrep
          pkgs.git
          pkgs.curl
          pkgs.xz
        ];
      };
    };
}
